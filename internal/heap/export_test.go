package heap

// SetDefaultLimit sets the limit for when Go has none, and returns what it was.
func SetDefaultLimit(bytes uint64) (was uint64) {
	was, defaultLimit = defaultLimit, bytes
	return was
}
