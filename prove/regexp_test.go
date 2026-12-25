package prove_test

import (
	"errors"
	"regexp"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

var (
	idRule      = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)
	versionRule = regexp.MustCompile(`^v?(\d+)\.(\d+)$`)
	spaces      = regexp.MustCompile(`\s+`)
)

func notClosed() string { return "a(b" }

func isID(name string) bool {
	for i, c := range name {
		isLetter := c >= 'a' && c <= 'z'
		if !isLetter && (i == 0 || c != '_' && (c < '0' || c > '9')) {
			return false
		}
	}
	return name != ""
}

func TestRegularExpressions(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(name string) bool { return idRule.MatchString(name) == isID(name) }, prove.MaxLength(6))
	prove.ForAll(t, func(text string) {
		if m := versionRule.FindStringSubmatch(text); m != nil {
			prove.Check(m[0] == text && m[1] != "" && strings.HasSuffix(text, m[1]+"."+m[2]))
		}
	}, prove.MaxLength(5))
	prove.ForAll(t, func(text string) {
		tidy := spaces.ReplaceAllString(text, " ")
		prove.Check(len(tidy) <= len(text) && !strings.Contains(tidy, "  "))
	}, prove.MaxLength(4))
	prove.ForAll(t, func(text string) { // the first way that matches wins, not the longest
		prove.Check(len(regexp.MustCompile("a|ab").FindString(text)) < 2)
	}, prove.MaxLength(4))
}

// libraryPanic returns what one of a few calls that always panic does that with.
func libraryPanic(which int8) (with any) {
	soft := errors.New("soft")
	defer func() { with = recover() }()
	switch which {
	case 0:
		text := notClosed()
		regexp.MustCompile(text)
	case 1:
		asSoft(soft, (**softError)(nil))
	case 2:
		asSoft(soft, 5)
	case 3:
		asSoft(soft, new(int))
	default:
		asSoft(soft, (*int)(nil))
	}
	return nil
}

func TestLibraryPanicsHoldText(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(which int8) { // the recheck runs it in real Go too
		want := "errors: target must be a non-nil pointer"
		switch which {
		case 0:
			want = "regexp: Compile(`a(b`): error parsing regexp: missing closing ): `a(b`"
		case 3:
			want = "errors: *target must be interface or implement error"
		}
		with := libraryPanic(which)
		text, isText := with.(string)
		_, isError := with.(error)
		prove.Check(isText && !isError && text == want)
	})
}

type softError struct{}

func (*softError) Error() string { return "soft" }

// asSoft is errors.As, but go vet doesn't mind what target is.
func asSoft(err error, target any) bool { return errors.As(err, target) }

type rule struct {
	name string
	is   *regexp.Regexp
}

func TestInputsThatMayHoldAnExpression(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(r *rule, name string) {
		prove.Check(!spaces.MatchString(name) || r == nil || r.name != name || spaces.MatchString(r.name))
	}, prove.MaxLength(2))
	r := newRecorder(t)
	prove.ForAll(r, func(re *regexp.Regexp) { prove.Check(re != spaces) })
	prove.ForAll(r, func(r *rule) { prove.Check(r == nil || r.is != spaces) })
	prove.ForAll(r, func(re *regexp.Regexp) {
		if re != nil {
			*re = regexp.Regexp{}
		}
		prove.Check(spaces.MatchString(" "))
	})
	require.Len(t, r.errors, 3)
	assert.Contains(t, r.errors[0], "re may be spaces")
	assert.Contains(t, r.errors[1], "r.is may be spaces")
	assert.Contains(t, r.errors[2], "looking inside a regexp.Regexp, or changing or copying one")
}

func TestExpressionsFromOutsideAPropertyThatChangeFirst(t *testing.T) {
	r := newRecorder(t)
	first := regexp.MustCompile("a|ab")
	longest := regexp.MustCompile("a|ab")
	longest.Longest()
	copied := &rule{is: regexp.MustCompile("a|ab")}
	*copied.is = *regexp.MustCompile("ab|a")
	prove.ForAll(r, func(x int) { prove.Check(first.FindString("ab") == "a") })
	prove.ForAll(r, func(x int) { prove.Check(longest.FindString("ab") == "a") })
	prove.ForAll(r, func(x int) { prove.Check(copied.is.FindString("ab") == "a") })
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	require.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], "a property that uses longest from outside it, which isn't set just once")
	assert.Contains(t, r.errors[1], "a property that uses copied from outside it, which isn't set just once")
}

func TestRegularExpressionsThatSomeTextBreaks(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(text string) {
		m := versionRule.FindStringSubmatch(text)
		prove.Check(m == nil || m[2] != "42")
	}, prove.MaxLength(5))
	prove.ForAll(r, func(text string, isStrict bool) {
		re := spaces
		if isStrict {
			re = nil
		}
		re.MatchString(text)
	})
	prove.ForAll(r, func(x int) { regexp.MustCompile(notClosed()) })
	prove.ForAll(r, func(x int) {
		re := regexp.MustCompile("ab")
		prove.Check(re == regexp.MustCompile("ab"))
	})
	require.Len(t, r.errors, 4)
	assert.Contains(t, r.errors[0], ".42")
	assert.Contains(t, r.errors[1], "nil pointer dereference")
	assert.Contains(t, r.errors[2], "regexp: Compile(`a(b`): error parsing regexp: missing closing ): `a(b`")
	assert.Contains(t, r.errors[3], `re is regexp.MustCompile("ab")`)
}
