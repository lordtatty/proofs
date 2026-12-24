package symex_test

import (
	"errors"
	"math"
	"reflect"
)

// This file is run as Go and also read by TestDeepEqualIsAsInGo, so it imports
// nothing but the standard library.

type deepList struct {
	Val  int8
	Next *deepList
}

type deepRecord struct {
	Name  string
	IDs   []string
	Rate  float64
	Inner *deepRecord
	Held  any
	_     int8
}

type deepSelf []deepSelf

type deepWeekday int8

type deepError struct{ Code int8 }

func (e *deepError) Error() string { return "code" }

// deepShared is what two values may have in common, where DeepEqual doesn't
// look inside.
type deepShared struct {
	Rates []float64
	Funcs []func()
	Table map[int8]float64
	Rate  *float64
	Err   error
	List  *deepList
}

func newDeepShared() *deepShared {
	nan := math.Float64frombits(0x7FF8000000000001)
	circle := &deepList{Val: 1}
	circle.Next = circle
	return &deepShared{
		Rates: []float64{nan, nan, 1}, Funcs: []func(){nil, func() {}}, Table: map[int8]float64{1: nan},
		Rate: &nan, Err: errors.New("shared"), List: circle,
	}
}

// deepShape returns one of 128 values, for x below 128, many of them alike.
func deepShape(x uint8, s *deepShared) any {
	low, bit0, bit1 := int8(x&3), x&1 != 0, x&2 != 0
	switch x >> 2 {
	case 0:
		return low
	case 1:
		return deepWeekday(low)
	case 2:
		return []int8{1, 2, low}[:x&3]
	case 3:
		if bit0 {
			return []int8(nil)
		}
		return []int8{}
	case 4:
		return s.Rates[x&1 : 2+x&1]
	case 5:
		return []float64{0, float64(low) / 2}
	case 6:
		zero := 0.0
		if bit0 {
			zero = -zero
		}
		return []float64{zero, 0}
	case 7:
		return s.Funcs[:x&3%3]
	case 8:
		return []func(){s.Funcs[x&1]}
	case 9:
		if bit0 {
			return s.Table
		}
		return map[int8]float64{1: math.Float64frombits(0x7FF8000000000001)}
	case 10:
		m := map[int8]float64{2: 3}
		m[low] = 1
		if bit1 {
			delete(m, 2)
			m[7] = 1
		}
		return m
	case 11:
		switch low {
		case 0:
			return map[int8]float64(nil)
		case 1:
			return map[int8]float64{}
		}
		return map[int8]float64{low: 0}
	case 12:
		if bit0 {
			return s.Rate
		}
		own := *s.Rate
		if bit1 {
			own = 1
		}
		return &own
	case 13:
		switch low {
		case 0:
			return nil
		case 1:
			return (*deepList)(nil)
		case 2:
			return s.List
		}
		return s.List.Next
	case 14: // circles of one, two or three
		a, b, c := &deepList{Val: 1}, &deepList{Val: 1}, &deepList{Val: 1}
		a.Next, b.Next, c.Next = b, c, a
		if bit0 {
			b.Next = a
		}
		if bit1 {
			b.Val = 2
		}
		return a
	case 15:
		a := &deepList{Val: 1, Next: &deepList{Val: 1}}
		if bit0 {
			a.Next.Next = a.Next
		}
		if bit1 {
			a.Next.Next = s.List
		}
		return a
	case 16:
		return deepRecord{Name: "ab"[:x&1], IDs: []string{"a", "b", "c"}[:low]}
	case 17:
		r := deepRecord{IDs: []string{}, Rate: 1}
		if bit0 {
			r.Inner = &deepRecord{Held: low, IDs: nil}
		}
		if bit1 {
			r.Inner = &r
		}
		return r
	case 18:
		r := deepRecord{}
		if bit0 {
			r.Held = deepRecord{}
		}
		if bit1 {
			r.Held = &deepRecord{}
		}
		return r
	case 19:
		return [2]deepRecord{{Name: "a"}, {IDs: []string{"a", "bc"[:1+x&1]}}}
	case 20:
		return [2]any{low, nil}
	case 21:
		return [2]any{deepWeekday(low), []any{s.Err}}
	case 22:
		return [2]any{deepWeekday(1), []any{s.Err, nil}[:1+x&1]}
	case 23:
		return error(&deepError{low})
	case 24:
		return s.Err
	case 25: // slices that hold themselves
		a := deepSelf{nil, nil}
		a[0] = a[:1]
		if bit0 {
			a[1] = deepSelf{}
		}
		if bit1 {
			return a[:1]
		}
		return a[1:]
	case 26:
		words := []string{"a", "ab", "abc", "b"}
		return map[string][]string{words[low]: words[:low], "b": nil}
	case 27:
		p, q := &low, &low
		if bit0 {
			own := low
			q = &own
		}
		return [2]*int8{p, q}
	case 28:
		return []byte("abca")[low:]
	case 29:
		return "abca"[low:]
	case 30:
		return []*deepRecord{{Name: "a"}, nil, {Rate: math.Float64frombits(0x7FF8000000000001)}}[:low]
	}
	return struct{ A, B any }{int8(x & 1), struct{}{}}
}

func deepSame(a, b uint8) bool {
	s := newDeepShared()
	return reflect.DeepEqual(deepShape(a, s), deepShape(b, s))
}
