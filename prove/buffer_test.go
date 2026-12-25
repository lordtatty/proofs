package prove_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"reflect"
	"strconv"
	"strings"
	"sync"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// version is written as many libraries do it.
type version struct {
	major, minor uint8
	label        string
}

func (v version) write(w io.Writer) error {
	if _, err := fmt.Fprintf(w, "v%d.%d", v.major, v.minor); err != nil {
		return err //nolint:wrapcheck // as the libraries do
	}
	if v.label != "" {
		_, err := fmt.Fprint(w, "-", v.label)
		return err //nolint:wrapcheck
	}
	return nil
}

// meter counts the bytes it is given, until it is full. It writes over them, which
// a Write method shouldn't do.
type meter struct{ count, most int }

func (m *meter) Write(p []byte) (int, error) {
	if m.count+len(p) > m.most {
		return 0, io.ErrShortWrite
	}
	m.count += len(p)
	clear(p)
	return len(p), nil
}

func TestWritingToABuffer(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(major, minor uint8, label string) {
		v := version{major, minor, label}
		var buf bytes.Buffer
		var b strings.Builder
		prove.Check(v.write(&buf) == nil && v.write(&b) == nil)
		prove.Check(buf.String() == b.String())
		prove.Check(strings.HasPrefix(b.String(), "v"+strconv.Itoa(int(major))+"."))
	}, prove.MaxLength(3))
	prove.ForAll(r, func(x int8) {
		m := &meter{most: 4}
		n, err := fmt.Fprintln(m, x)
		prove.Check(errors.Is(err, io.ErrShortWrite) == (x <= -100))
		prove.Check(n == m.count)
	})
	prove.ForAll(r, func(x uint8) {
		b := strconv.AppendUint([]byte("x="), uint64(x), 10)
		b = fmt.Appendf(b, ", y=%d", x)
		prove.Check(string(b) == fmt.Sprintf("x=%d, y=%d", x, x))
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 3)
}

// A buffer's array may be shared with a slice that code still uses. Which one
// a write goes to must be as it really is.
func TestSlicesThatShareABuffer(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(a, b byte) { // there is room, so it writes to the array it was given
		array := []byte{1, 2, 3, 4, 5, 6}
		buf := bytes.NewBuffer(array[:0])
		buf.WriteByte(a)
		buf.WriteRune('é')
		prove.Check(array[0] == a && string(array[1:3]) == "é")
		prove.Check(array[3] == 4 && array[4] == 5) // though WriteRune makes room for these too
		array[0] = b
		prove.Check(buf.Bytes()[0] == b)
	})
	prove.ForAll(r, func(a byte) { // there is no room, so it doesn't
		array := []byte{1, 2}
		buf := bytes.NewBuffer(array)
		buf.WriteByte(a)
		array[0] = 9
		prove.Check(buf.String() == string([]byte{1, 2, a}))
	})
	prove.ForAll(r, func(a byte) { // what has been read makes no difference
		buf := bytes.NewBufferString("ab")
		first, err := buf.ReadByte()
		buf.WriteByte(a)
		prove.Check(err == nil && first == 'a' && buf.Len() == 2)
		prove.Check(buf.String() == string([]byte{'b', a}))
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 3)
}

// What Go leaves in the room past the end of a buffer is anyone's guess.
func TestSpareRoomInABuffer(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(c byte) {
		b := bytes.NewBufferString("abcd")
		b.Truncate(1)
		b.Grow(3)
		prove.Check(b.Bytes()[:3][2] == 0)
	})
	prove.ForAll(r, func(c byte) { // what is unread moves to the start, over 9
		array := make([]byte, 14, 16)
		array[0] = 9
		b := bytes.NewBuffer(array)
		b.Next(13)
		b.WriteString("abc")
		prove.Check(array[0] == 9)
	})
	prove.ForAll(r, func(c byte) {
		one, other := bytes.NewBufferString("a"), bytes.NewBufferString("a")
		prove.Check(reflect.DeepEqual(one, other))
	})
	prove.ForAll(r, func(c byte) {
		var one, other madeFromBuffer
		prove.Check(reflect.DeepEqual(one, other))
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 4)
	assert.Contains(t, r.errors[0], "what is in the spare capacity of a bytes.Buffer, which Go doesn't promise")
	assert.Contains(t, r.errors[1], "prove.Check(array[0] == 9)")
	assert.Contains(t, r.errors[2], "unsupported: comparing two of bytes.Buffer")
	assert.Contains(t, r.errors[3], "unsupported: comparing two of bytes.Buffer")
}

type madeFromBuffer bytes.Buffer

// Grow may drop what has been read, and then UnreadByte gives nothing back, though it
// returns no error.
func TestUnreadingAfterGrow(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(c byte) {
		b := bytes.NewBuffer([]byte{c, 'b'}) // which has no room
		_, _ = b.ReadByte()
		b.Grow(60)
		prove.Check(b.UnreadByte() == nil && b.String() == "b")
	})
	prove.ForAll(r, func(c byte) {
		b := bytes.NewBufferString("ab")
		_, _ = b.ReadByte()
		b.Grow(60)
		prove.Check(b.UnreadByte() == nil && b.String() == "ab")
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "cannot prove: ")
}

func TestABufferThatIsAnInput(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(b bytes.Buffer) { fmt.Fprint(&b, "a") })
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "the code looks at b.buf, which is unexported in another package")
}

type holdsBytes struct{ held []byte }

// A field that is about to be written to doesn't share its array with the slice
// that it is given, but another one may.
func TestAppendingToAField(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x byte) {
		one, other := &holdsBytes{make([]byte, 0, 8)}, &holdsBytes{}
		for _, to := range []*holdsBytes{one, other} {
			more := append(one.held[:0], x)
			to.held = more
			x++
		}
		prove.Check(one.held[0] == x-1)
	})
	prove.ForAll(r, func(x byte, isOne bool) {
		one, other := &holdsBytes{make([]byte, 1, 8)}, &holdsBytes{}
		to := other
		if isOne {
			to = one
		}
		to.held = append(one.held[:0], x)
		prove.Check(one.held[0] == x)
	})
	prove.ForAll(r, func(x byte, isOther bool) {
		one, other := &holdsBytes{make([]byte, 1, 8)}, &holdsBytes{}
		to := one
		if isOther {
			to = other
		}
		to.held = append(one.held[:0], x)
		prove.Check(one.held[0] == x)
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 3)
}

type inBackground struct {
	wg    *sync.WaitGroup
	first *byte
}

func (b inBackground) Write(p []byte) (int, error) {
	b.wg.Go(func() { *b.first = p[0] }) // package fmt may have used p for something else by then
	return len(p), nil
}

func TestWriterThatIsNotDoneWhenItReturns(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x bool) {
		var wg sync.WaitGroup
		var first byte
		_, _ = fmt.Fprint(inBackground{&wg, &first}, x)
		wg.Wait()
		prove.Check(first == 't' || first == 'f')
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "cannot prove")
}

type keeper struct{ kept []byte }

func (k *keeper) Write(p []byte) (int, error) {
	k.kept = p
	return len(p), nil
}

// lineKeeper keeps each line it is given, with a newline after it.
type lineKeeper struct{ lines [][]byte }

func (k *lineKeeper) Write(p []byte) (int, error) {
	size := len(p) // so that nothing uses p after append does
	k.lines = append(k.lines, withNewline(p))
	return size, nil
}

// withNewline may write in the spare capacity of line, which a Write method isn't
// meant to do.
func withNewline(line []byte) []byte { return append(line, '\n') }

type lineCopier struct{ text []byte }

func (c *lineCopier) Write(p []byte) (int, error) {
	size := len(p)
	c.text = append(c.text, withNewline(p)...)
	return size, nil
}

func TestWriterThatKeepsWhatItAppendsTo(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x bool) bool {
		k := &lineKeeper{}
		_, _ = fmt.Fprint(k, "a")
		_, _ = fmt.Fprint(k, "b") // in the array that "a" was in
		return string(k.lines[0]) == "a\n"
	}, prove.Recheck(false))
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "unsupported: fmt.Fprint to something whose Write method keeps the slice it is given")

	prove.ForAll(t, func(x uint8) bool {
		c := &lineCopier{}
		_, _ = fmt.Fprint(c, x%10)
		_, _ = fmt.Fprint(c, "b")
		return len(c.text) == 4 && c.text[0] == '0'+x%10
	})
}

func TestWritingToANilBuffer(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x byte) {
		var buf *bytes.Buffer
		buf.WriteByte(x)
	})
	prove.ForAll(r, func(x byte) {
		var buf *bytes.Buffer
		_, _ = fmt.Fprint(buf, x)
	})
	prove.ForAll(r, func(x byte) {
		var b *strings.Builder
		b.WriteByte(x)
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 3)
	for _, err := range r.errors {
		assert.Contains(t, err, "panics with x = 0: nil pointer dereference")
	}
}

// notNil says whether it was ever given nil.
type notNil struct{ is bool }

func (n *notNil) Write(p []byte) (int, error) {
	n.is = p != nil
	return len(p), nil
}

func TestWrongRulesAboutBuffers(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x uint8, s string) {
		var b strings.Builder
		fmt.Fprintf(&b, "%d%s", x, s)
		prove.Check(b.Len() < 6)
	}, prove.MaxLength(3))
	prove.ForAll(r, func(x uint8) {
		var w io.Writer
		if x != 7 {
			w = io.Discard
		}
		_, _ = fmt.Fprint(w, x)
	})
	prove.ForAll(r, func(x uint8) {
		k := &keeper{}
		_, _ = fmt.Fprint(k, x)
		prove.Check(string(k.kept) == fmt.Sprint(x))
	})
	prove.ForAll(r, func(x byte) { // Go has room for this in the same array, though it doesn't promise so
		var buf bytes.Buffer
		buf.WriteString("ab")
		held := buf.Bytes()
		buf.WriteByte('c')
		held[0] = x
		prove.Check(buf.String() == "abc")
	})
	prove.ForAll(r, func(x byte) {
		var buf bytes.Buffer
		buf.WriteString("abcd")
		buf.Next(2)
		held := buf.Bytes()
		buf.WriteByte('c')
		held[0] = x
		prove.Check(buf.String() == "cdc")
	})
	prove.ForAll(r, func(x string) {
		n := &notNil{}
		_, _ = fmt.Fprint(n, x)
		prove.Check(n.is)
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 6)
	assert.Contains(t, r.errors[0], "b.Len() is 6")
	assert.Contains(t, r.errors[1], "panics with x = 7: nil pointer dereference")
	assert.Contains(t, r.errors[2], "unsupported: fmt.Fprint to something whose Write method keeps the slice it is given")
	assert.Contains(t, r.errors[5], "whether fmt.Fprint gives Write a nil slice when there is no text, which Go doesn't promise")
}

func TestSearchingForARune(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(c rune) {
		prove.Check(strings.ContainsRune("+-*", c) == (c == '+' || c == '-' || c == '*'))
		prove.Check(strings.IndexRune("abca", c) <= 2)
	})
	prove.ForAll(r, func(s string) {
		prove.Check(strings.IndexRune(s, 'é') == strings.Index(s, "é"))
		prove.Check(strings.IndexRune(s, 'a') == strings.IndexByte(s, 'a'))
		prove.Check(!strings.ContainsRune(s, 0xD800))
		prove.Check(strings.ContainsRune(s, '\uFFFD') == (!utf8.ValidString(s) || strings.Contains(s, "\uFFFD")))
	}, prove.MaxLength(3))
	prove.ForAll(r, func(c rune) { // U+FFFD is found where text isn't valid
		prove.Check(!strings.ContainsRune("\xff", c))
	})
	assert.Len(t, r.logs, 2)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "c = 65533")
}

// quoteMeta puts a backslash before each star.
func quoteMeta(s string) string {
	quoted := make([]byte, 2*len(s))
	n := 0
	for i := range len(s) {
		if bytes.IndexByte(stars, s[i]) >= 0 {
			quoted[n] = '\\'
			n++
		}
		quoted[n] = s[i]
		n++
	}
	return string(quoted[:n])
}

var stars = []byte{'*'}

func TestMakingRoomForMoreThanTheInput(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(s string) {
		prove.Check(quoteMeta(s) == strings.ReplaceAll(s, "*", `\*`))
	}, prove.MaxLength(3))
	prove.ForAll(r, func(n uint8) {
		prove.Check(len(make([]int, n)) < 200)
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "make needs room for more than 3 elements")
}
