package term

// Mask is Sort.mask for bit-vectors of the given width, for tests.
func Mask(width int) uint64 { return Sort{width}.mask() }

// SignedDivRem is signedDivRem for the given width, for tests.
func SignedDivRem(k Kind, a, b uint64, width int) uint64 {
	return signedDivRem(k, a, b, Sort{width})
}
