// Package prooftest helps this module's own tests expect a proof to fail.
package prooftest

import (
	"fmt"
	"testing"
)

// FailuresOf returns the failures that prove reports to the testing.TB it is
// given, without failing t.
func FailuresOf(t testing.TB, prove func(testing.TB)) []string {
	r := &recorder{TB: t}
	prove(r)
	return r.failures
}

type recorder struct {
	testing.TB
	failures []string
}

func (r *recorder) Errorf(format string, args ...any) {
	r.failures = append(r.failures, fmt.Sprintf(format, args...))
}

func (r *recorder) Fatalf(format string, args ...any) { r.Errorf(format, args...) }
