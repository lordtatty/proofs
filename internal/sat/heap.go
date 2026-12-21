package sat

// varHeap is a binary max-heap of variables ordered by activity, so the
// solver can always branch on the most active unassigned variable.
type varHeap struct {
	activity *[]float64
	heap     []Var
	index    []int // position of each variable in heap, or -1 if absent
}

func (h *varHeap) less(a, b Var) bool { return (*h.activity)[a] > (*h.activity)[b] }

func (h *varHeap) empty() bool { return len(h.heap) == 0 }

func (h *varHeap) contains(v Var) bool { return int(v) < len(h.index) && h.index[v] >= 0 }

func (h *varHeap) insert(v Var) {
	for int(v) >= len(h.index) {
		h.index = append(h.index, -1)
	}
	if h.contains(v) {
		return
	}
	h.index[v] = len(h.heap)
	h.heap = append(h.heap, v)
	h.up(len(h.heap) - 1)
}

// increased restores heap order after v's activity went up.
func (h *varHeap) increased(v Var) {
	if h.contains(v) {
		h.up(h.index[v])
	}
}

func (h *varHeap) removeMax() Var {
	top := h.heap[0]
	last := len(h.heap) - 1
	h.swap(0, last)
	h.heap = h.heap[:last]
	h.index[top] = -1
	if last > 0 {
		h.down(0)
	}
	return top
}

func (h *varHeap) up(i int) {
	for i > 0 {
		parent := (i - 1) / 2
		if !h.less(h.heap[i], h.heap[parent]) {
			return
		}
		h.swap(i, parent)
		i = parent
	}
}

func (h *varHeap) down(i int) {
	n := len(h.heap)
	for {
		best := i
		l, r := 2*i+1, 2*i+2
		if l < n && h.less(h.heap[l], h.heap[best]) {
			best = l
		}
		if r < n && h.less(h.heap[r], h.heap[best]) {
			best = r
		}
		if best == i {
			return
		}
		h.swap(i, best)
		i = best
	}
}

func (h *varHeap) swap(i, j int) {
	h.heap[i], h.heap[j] = h.heap[j], h.heap[i]
	h.index[h.heap[i]] = i
	h.index[h.heap[j]] = j
}
