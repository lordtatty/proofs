package provably_test

import (
	"errors"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably"
)

type shape interface{ area() int8 }

type square int8

func (s square) area() int8 { return int8(s) }

type tile struct{ size int8 }

func (t tile) area() int8 { return t.size }

func shapeOf(x int8) shape {
	switch x {
	case 1:
		return nil
	case 2:
		return (*tile)(nil) // has an area method, which can't copy a nil tile
	}
	return square(x)
}

func TestMistakesWithInterfacesAreFound(t *testing.T) {
	cases := map[string]struct {
		prove func(testing.TB)
		want  string
	}{
		"method of nil": {
			func(t testing.TB) {
				provably.ForAll(t, func(x int8) bool { return x == 2 || shapeOf(x).area() == x })
			},
			`^panics with x = 1: nil pointer dereference at interface_test\.go:\d+:\d+$`,
		},
		"value method of a nil pointer": {
			func(t testing.TB) {
				provably.ForAll(t, func(x int8) bool { return x == 1 || shapeOf(x).area() == x })
			},
			`^panics with x = 2: nil pointer dereference`,
		},
		"wrong type": {
			func(t testing.TB) {
				provably.ForAll(t, func(x int8) bool { return x == 1 || shapeOf(x).(square) == square(x) })
			},
			`^panics with x = 2: the interface doesn't hold a .*square at interface_test\.go:\d+:\d+$`,
		},
		"wrong interface": {
			func(t testing.TB) {
				provably.ForAll(t, func(x int8) bool { return any(shapeOf(x)).(shape) != nil })
			},
			`^panics with x = 1: the interface doesn't hold a .*shape at interface_test\.go:\d+:\d+$`,
		},
		"nil target": {
			func(t testing.TB) {
				provably.ForAll(t, func(x int8) bool {
					var err error
					if x == 5 {
						err = errors.New("five")
					}
					var target **missing
					return !errors.As(err, target)
				})
			},
			`^panics with x = 5: errors\.As needs a target that isn't nil`,
		},
	}
	for name, c := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			c.prove(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Regexp(t, c.want, r.errors[0])
			}
		})
	}
}

type missing struct{}

func (m *missing) Error() string { return "missing" }

func TestErrorThatWrapsItselfCannotBeProved(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(x int) bool {
		loop := &wrapper{}
		loop.inner = loop
		return !errors.Is(loop, &wrapper{}) // never returns
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove: ")
		assert.Contains(t, r.errors[0], "an error wraps others more than 16 deep")
	}
}

type wrapper struct{ inner error }

func (w *wrapper) Error() string { return "wrapper" }

func (w *wrapper) Unwrap() error { return w.inner }
