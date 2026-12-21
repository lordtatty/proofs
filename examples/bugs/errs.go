package bugs

import (
	"errors"
	"fmt"
)

var (
	ErrEmpty = errors.New("empty")
	ErrLimit = errors.New("over the limit")
)

func readAmount(amount int) (int, error) {
	if amount <= 0 {
		return 0, ErrEmpty
	}
	return amount, nil
}

// Read loses the error, as the inner err is a new variable.
func Read(amount int, needed bool) (int, error) {
	var err error
	if needed {
		amount, err := readAmount(amount)
		_, _ = amount, err
	}
	return amount, err
}

func ReadFixed(amount int, needed bool) (int, error) {
	var err error
	if needed {
		amount, err = readAmount(amount)
	}
	return amount, err
}

type LimitError struct{ Over int }

func (e *LimitError) Error() string { return "over the limit" }

// WithinLimit always returns an error that isn't nil, as an interface that
// holds a nil pointer isn't nil itself.
func WithinLimit(amount, limit int) error {
	var err *LimitError
	if amount > limit {
		err = &LimitError{amount - limit}
	}
	return err
}

func WithinLimitFixed(amount, limit int) error {
	if amount > limit {
		return &LimitError{amount - limit}
	}
	return nil
}

func spend(amount, limit int) error {
	if amount > limit {
		return fmt.Errorf("spending: %w", ErrLimit)
	}
	return nil
}

// IsOverLimit misses the error, as spend wraps it in another.
func IsOverLimit(amount, limit int) bool { return spend(amount, limit) == ErrLimit }

func IsOverLimitFixed(amount, limit int) bool { return errors.Is(spend(amount, limit), ErrLimit) }

// Audit logs what done was when it was deferred, which is always 0.
func Audit(steps uint8, log func(done uint8)) {
	done := uint8(0)
	defer log(done)
	done += steps //nolint:ineffassign // this is the bug
}

func AuditFixed(steps uint8, log func(done uint8)) {
	done := uint8(0)
	defer func() { log(done) }()
	done += steps
}

func rescue() { _ = recover() }

// Safely doesn't stop a panic, as recover only works in the deferred function
// itself.
func Safely(f func()) {
	defer func() { rescue() }()
	f()
}

func SafelyFixed(f func()) {
	defer rescue()
	f()
}

// Counter's Add changes a copy of it.
type Counter struct{ Count int }

func (c Counter) Add(n int) { c.Count += n } //nolint:staticcheck // this is the bug

func (c *Counter) AddFixed(n int) { c.Count += n }
