package sat

// Luby is luby, for tests. It is a function, as proofs can't follow variables.
func Luby(i int) int { return luby(i) }

// Heap is a varHeap over a set of activities, for tests.
type Heap struct{ h *varHeap }

// HeapOf returns the heap of variables 0, 1, 2 and so on, each with one of
// activities.
func HeapOf(activities []float64) Heap {
	h := &varHeap{activity: &activities}
	for v := range activities {
		h.insert(Var(v))
	}
	return Heap{h}
}

// RemoveMax is varHeap.removeMax.
func (h Heap) RemoveMax() Var { return h.h.removeMax() }

// Raise makes v's activity to and puts v where it belongs.
func (h Heap) Raise(v Var, to float64) {
	(*h.h.activity)[v] = to
	h.h.increased(v)
}

// Contains is varHeap.contains.
func (h Heap) Contains(v Var) bool { return h.h.contains(v) }
