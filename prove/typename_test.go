package prove_test

import (
	"errors"
	"fmt"
	"testing"
	"unsafe"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type carton[T any] []T

// nameInside is the name of a type that is declared inside a generic function.
func nameInside[T any]() string {
	type label int
	return fmt.Sprintf("%T", label(1))
}

// TestTypeNamesAreThoseThatGoPrints is about types whose name fmt prints in
// another way than Go code writes them.
func TestTypeNamesAreThoseThatGoPrints(t *testing.T) {
	r := newRecorder(t)
	names := func(x int) string {
		b := byte(x)
		return fmt.Sprintf("%T %T %T %T %T %T %T", b, []byte{b}, map[string]any{}, [2]rune{}, &x, []error{}, []unsafe.Pointer{})
	}
	const want = "uint8 []uint8 map[string]interface {} [2]int32 *int []error []unsafe.Pointer"
	assert.Equal(t, want, names(1))
	prove.ForAll(r, func(x int) { prove.Check(names(x) == want) })
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestTypeNamesThatAreNotKnown(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) { prove.Check(fmt.Sprintf("%T", carton[byte]{}) == "prove_test.carton[byte]") })
	assert.Equal(t, "prove_test.label[int]", nameInside[int]())
	prove.ForAll(r, func(x int) { prove.Check(nameInside[int]() == "prove_test.label") })
	prove.ForAll(r, func(x int) { prove.Check(fmt.Sprintf("%T", errors.New("a")) == "*modelledError") })
	prove.ForAll(r, func(x int) { prove.Check(fmt.Sprintf("%T", struct{ A any }{}) == "struct{A any}") })
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 4)
	for _, e := range r.errors {
		assert.Contains(t, e, "cannot prove: ")
		assert.Contains(t, e, "with the name of the type ")
	}
}
