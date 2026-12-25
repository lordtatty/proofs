package verdict

import (
	"fmt"
	"math"
	"math/rand/v2"
	"reflect"
	"slices"
	"time"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// recheckedOnSmall returns proved, the verdict on prop translated as tr, unless
// running prop shows it false for some small input. It tries every one there is if
// that is at most maxSmall, and otherwise a mix, the same each time. Half of those
// start from one of known, inputs that Given allows, as it may leave out nearly all
// others. It stops at the deadline.
func recheckedOnSmall(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved Verdict, known []term.Env) Verdict {
	s := newSmallInputs(prop, tr)
	for n := 0; s.next(n, known); n++ {
		if sat.Passed(deadline) {
			break
		}
		if s.runsTooLong() {
			continue
		}
		args, _ := goArgs(tr, prop, s.env)
		if why := disagreement(prop, args); why != "" {
			args, inside := goArgs(tr, prop, s.env) // as prop may have changed them
			return Verdict{Outcome: InternalError, Inputs: described(tr.Params, args, inside), Reason: why}
		}
	}
	return proved
}

// smallInputs makes small inputs for prop, as values for the variables in tr.
type smallInputs struct {
	tr      *symex.Translation
	prop    reflect.Value
	limits  *term.Steps      // when the code goes round a loop too often to follow, or nil for never
	numbers map[int][]uint64 // those the code uses, by their width in bits
	choices choices

	env      term.Env
	hidesAny bool            // whether part of the inputs is unseen
	like     term.Env        // an input to stay close to, or nil
	made     map[string]bool // the pointers in env that point at something

	// For pointers that point inside something else. room is how many parts there
	// are of what each pointer or slice leads to, or a lot for a pointer. Those that
	// are equal to another have none of their own.
	room  map[string]int
	alone []symex.Input // the pointers with room of their own that leads nowhere else
}

func newSmallInputs(prop reflect.Value, tr *symex.Translation) *smallInputs {
	s := &smallInputs{tr: tr, prop: prop, numbers: numbersIn(tr)}
	if limits := anyOf(tr.Limits); !limits.IsFalse() {
		s.limits = term.StepsOf(limits)
	}
	s.start()
	return s
}

// start gets ready to make the first input. It counts them first, to see whether to
// try every one.
func (s *smallInputs) start() {
	for range maxSmall {
		s.make()
		if !s.choices.advance() {
			s.choices = choices{}
			return
		}
	}
	s.choices = choices{random: rand.New(rand.NewPCG(1, 2))} //nolint:gosec // it only has to vary
}

// next makes input n, counted from 0, and reports whether there is one. Half of
// them are like one of known, unless this tries every one.
func (s *smallInputs) next(n int, known []term.Env) bool {
	switch {
	case s.choices.random == nil:
		if n > 0 && !s.choices.advance() {
			return false
		}
	case n%2 == 0 && len(known) > 0:
		s.like = known[n/2%len(known)]
	default:
		s.like = nil
	}
	s.make()
	return n < maxSmall
}

// runsTooLong reports whether the code may go round a loop too often to follow.
// As the property is proved, Given leaves such inputs out, but perhaps only after
// a loop that takes for ever.
func (s *smallInputs) runsTooLong() bool {
	if s.limits == nil {
		return false
	}
	for try := range uint64(s.waysToChoose()) {
		for _, v := range s.tr.Choices {
			s.env[v.Name()] = -(try & 1) // every bit 0, or every bit 1
		}
		for _, r := range s.tr.Rows {
			if r.Index.Kind() == term.KindVar {
				s.env[r.Index.Name()] = uint64(r.Of[int(try/2)%len(r.Of)])
			}
		}
		if s.limits.EvalAll(s.env)[0] == 1 {
			return true
		}
	}
	return false
}

// waysToChoose returns how many of the ways that the code may go for one input
// to look at: two for each row of the longest table.
func (s *smallInputs) waysToChoose() int {
	if len(s.tr.Rows)+len(s.tr.Choices) == 0 {
		return 1
	}
	longest := 1
	for _, r := range s.tr.Rows {
		longest = max(longest, len(r.Of))
	}
	return 2 * longest
}

func (s *smallInputs) make() {
	s.env, s.made, s.room, s.alone = term.Env{}, map[string]bool{}, map[string]int{}, nil
	for _, v := range s.tr.Vars {
		s.env[v.Name()] = 0
	}
	s.choices.at = 0
	for i, p := range s.tr.Params {
		s.fill(s.prop.Type().In(i), p)
	}
	s.pointInside()
	if s.hidesAny {
		s.env[junkVar] = uint64(s.choices.of(2))
	}
}

// fill chooses the variables of in, a value of type typ. It goes through them in
// the same order as builder.
func (s *smallInputs) fill(typ reflect.Type, in symex.Input) {
	switch {
	case in.Unseen:
		s.fillUnseen(typ, in)
		return
	case typ == timeType:
		s.fillTime(in)
		return
	case isZonePointer(typ):
		s.fillZone(in)
		return
	}
	switch typ.Kind() {
	case reflect.Struct:
		for i := range typ.NumField() {
			s.fill(typ.Field(i).Type, in.Parts[i])
		}
	case reflect.Array:
		for _, part := range in.Parts {
			s.fill(typ.Elem(), part)
		}
	case reflect.Pointer:
		s.fillPointer(typ, in)
	case reflect.Interface: // an error
		if !s.isNil(in) {
			s.fill(reflect.TypeFor[string](), in.Parts[0])
		}
	case reflect.Slice, reflect.Map, reflect.String:
		s.fillRow(typ, in)
	default:
		s.fillNumber(typ, in)
	}
}

// fillRow is fill for a slice, a map or a string.
func (s *smallInputs) fillRow(typ reflect.Type, in symex.Input) {
	if typ.Kind() == reflect.String {
		for i := range s.length(in) {
			s.choose(in.Parts[i].Var, smallBytes)
		}
		return
	}
	if s.isNil(in) {
		return
	}
	length := s.length(in)
	if typ.Kind() == reflect.Slice {
		s.room[in.Name] = length
	}
	for i := range length {
		if typ.Kind() == reflect.Map {
			s.fill(typ.Key(), in.Keys[i])
		}
		s.fill(typ.Elem(), in.Parts[i])
	}
}

// fillNumber is fill for a number or a bool.
func (s *smallInputs) fillNumber(typ reflect.Type, in symex.Input) {
	switch typ.Kind() {
	case reflect.Float32:
		s.choose(in.Var, smallFloat32s)
	case reflect.Float64:
		s.choose(in.Var, smallFloat64s)
	case reflect.Bool:
		s.choose(in.Var, []uint64{0, 1})
	default:
		s.choose(in.Var, smallNumbers(typ))
	}
}

// fillPointer makes in nil, equal to one that is made already, or a new one.
func (s *smallInputs) fillPointer(typ reflect.Type, in symex.Input) {
	if s.isNil(in) {
		return
	}
	var others []*term.Term
	for _, same := range in.SameAs {
		if s.made[same.Name] {
			others = append(others, same.When)
		}
	}
	s.made[in.Name] = true
	isNew := len(in.Parts) > 0
	switch {
	case !isNew && len(others) == 0: // it is as far as the proof follows
		s.env[in.IsNil.Name()] = 1
		s.made[in.Name] = false
	case s.oneOf(others, isNew):
	default:
		before := len(s.made) + len(s.room)
		s.fill(typ.Elem(), in.Parts[0])
		if len(s.made)+len(s.room) == before {
			s.alone = append(s.alone, in)
		}
		s.room[in.Name] = math.MaxInt
	}
}

// pointInside makes some of the pointers that have a variable of their own point
// inside something else instead. Only those that lead no further can do so, or
// others might be equal to what they led to.
func (s *smallInputs) pointInside() {
	isUsed := map[string]bool{} // what one of them points inside
	for _, in := range s.alone {
		if in.Inside == nil || isUsed[in.Name] {
			continue
		}
		var spots []int // counting from 1
		for i, p := range in.Inside.Parts {
			if p.Of != "" && p.Of != in.Name && p.Path[0] < s.room[p.Of] {
				spots = append(spots, i+1)
			}
		}
		name := in.Inside.Spot.Name()
		spot := int(s.like[name])
		if s.like == nil || !slices.Contains(append(spots, 0), spot) || !s.stays() {
			spot = append(spots, 0)[s.choices.of(len(spots)+1)]
		}
		if spot > 0 {
			s.env[name] = uint64(spot)
			isUsed[in.Inside.Parts[spot-1].Of] = true
			delete(s.room, in.Name)
		}
	}
}

// oneOf sets one of flags, unless it chooses none of them, which only orNone
// allows. It reports whether it did.
func (s *smallInputs) oneOf(flags []*term.Term, orNone bool) bool {
	if i := slices.IndexFunc(flags, func(f *term.Term) bool { return s.like[f.Name()] == 1 }); i >= 0 && s.stays() {
		s.env[flags[i].Name()] = 1
		return true
	}
	options := len(flags)
	if orNone {
		options++
	}
	i := s.choices.of(options)
	if i == len(flags) {
		return false
	}
	s.env[flags[i].Name()] = 1
	return true
}

// fillTime makes in the zero time, or one close to now, in any time zone.
func (s *smallInputs) fillTime(in symex.Input) {
	wall, ext := in.Parts[timeWall].Var, in.Parts[timeExt].Var
	if s.like != nil && s.stays() {
		s.env[wall.Name()], s.env[ext.Name()] = s.like[wall.Name()], s.like[ext.Name()]
	} else {
		const hasMonotonic, year2020 = 1 << 63, 63713433600 // seconds from year 1
		times := [][2]uint64{{0, 0}, {0, 1}, {999_999_999, year2020}, {0, year2020 + 1}, {hasMonotonic | 1<<32, 1}, {hasMonotonic | 1<<32 | 1, 0}}
		chosen := times[s.choices.of(len(times))]
		s.env[wall.Name()], s.env[ext.Name()] = chosen[0], chosen[1]
	}
	s.fillZone(in.Parts[timeLoc])
}

// fillZone makes in, a pointer to a time zone, nil or any that there is.
func (s *smallInputs) fillZone(in symex.Input) {
	if s.isNil(in) {
		return
	}
	var zones []*term.Term
	for _, same := range in.SameAs {
		if s.made[same.Name] || same.Name == symex.UTCZone || same.Name == symex.LocalZone {
			zones = append(zones, same.When)
		}
	}
	s.made[in.Name] = !s.oneOf(zones, true)
}

func (s *smallInputs) isNil(in symex.Input) bool {
	s.choose(in.IsNil, []uint64{0, 1})
	return s.env[in.IsNil.Name()] == 1
}

// length chooses how long in is, up to as long as the proof covers.
func (s *smallInputs) length(in symex.Input) int {
	if name := in.Len.Name(); s.like != nil && s.like[name] <= uint64(len(in.Parts)) && s.stays() {
		s.env[name] = s.like[name]
	} else {
		n := s.choices.of(len(in.Parts) + 1)
		if s.choices.random != nil {
			n = min(n, s.choices.of(len(in.Parts)+1)) // short ones are quicker, and more often break a rule
		}
		s.env[name] = uint64(n)
	}
	return int(s.env[in.Len.Name()])
}

// choose gives v one of small. If there are too many inputs to try them all, it
// may also be one of the numbers that the code uses, or next to it.
func (s *smallInputs) choose(v *term.Term, small []uint64) {
	name, used := v.Name(), s.numbers[v.Sort().Width()]
	switch {
	case s.like != nil && s.stays():
		s.env[name] = s.like[name]
	case s.choices.random != nil && !v.Sort().IsBool() && len(used) > 0 && s.choices.of(3) == 0:
		s.env[name] = used[s.choices.of(len(used))] + uint64(s.choices.of(3)) - 1
	default:
		s.env[name] = small[s.choices.of(len(small))]
	}
}

// stays reports whether to keep the next variable as it is in like.
func (s *smallInputs) stays() bool { return s.choices.of(4) > 0 }

var (
	smallBytes    = []uint64{'a', 'b', 'A', ' ', '0', 0, 0xff}
	smallFloat32s = bitsOf(func(f float64) uint64 { return uint64(math.Float32bits(float32(f))) })
	smallFloat64s = bitsOf(math.Float64bits)
)

func bitsOf(bits func(float64) uint64) []uint64 {
	var all []uint64
	for _, f := range []float64{0, 1, -1, 0.5, 3, math.Copysign(0, -1), math.Inf(1), math.Inf(-1), math.NaN(), 1e30} {
		all = append(all, bits(f))
	}
	return all
}

// smallNumbers returns the smallest integers of type typ, and its limits.
func smallNumbers(typ reflect.Type) []uint64 {
	numbers := []uint64{0, 1, 2, 3, ^uint64(0)} // the last is -1, or the most
	if typ.Kind() <= reflect.Int64 {
		lowest := uint64(1) << (typ.Bits() - 1)
		numbers = append(numbers, ^uint64(0)-1, lowest, lowest-1)
	}
	return numbers
}

// maxNumbers limits how many numbers of each width to take from the formulas.
const maxNumbers = 100

// numbersIn returns the constants in the formulas of tr, by their width.
func numbersIn(tr *symex.Translation) map[int][]uint64 {
	found, seen := map[int][]uint64{}, map[*term.Term]bool{}
	left := []*term.Term{tr.Result, tr.Assumptions, anyOf(tr.Panics), anyOf(tr.Checks)}
	for len(left) > 0 {
		t := left[len(left)-1]
		left = left[:len(left)-1]
		if seen[t] {
			continue
		}
		seen[t] = true
		if width := t.Sort().Width(); t.Kind() == term.KindConst && len(found[width]) < maxNumbers && !slices.Contains(found[width], t.Value()) {
			found[width] = append(found[width], t.Value())
		}
		left = append(left, t.Args()...)
	}
	return found
}

// choices makes a series of choices. Unless random is set, it goes through every
// series there is, one after another.
type choices struct {
	random *rand.Rand
	taken  []choice
	at     int // how many are made so far in this series
}

type choice struct{ chosen, options int }

// of returns a number from 0 to options-1.
func (c *choices) of(options int) int {
	if c.random != nil {
		return c.random.IntN(options)
	}
	if c.at == len(c.taken) {
		c.taken = append(c.taken, choice{0, options})
	}
	next := c.taken[c.at]
	if next.options != options {
		panic(fmt.Sprintf("verdict: choice %d has %d options, and had %d", c.at, options, next.options))
	}
	c.at++
	return next.chosen
}

// advance goes on to the next series, and reports whether there is one.
func (c *choices) advance() bool {
	for i, last := range slices.Backward(c.taken) {
		if last.chosen+1 < last.options {
			c.taken = append(c.taken[:i], choice{last.chosen + 1, last.options})
			return true
		}
	}
	return false
}
