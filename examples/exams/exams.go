// Package exams shows times: signing off an exam and noting when.
package exams

import (
	"errors"
	"time"
)

// Question is one question of an exam. Previous is what it was before its last
// edit, or nil.
type Question struct {
	Text              string
	Approved, LeftOut bool
	Previous          *Question
}

// Exam is a set of questions. SignedOffAt is nil until it is signed off.
type Exam struct {
	Questions   []Question
	SignedOffAt *time.Time
}

// ErrNotReady is why an exam with undecided questions can't be signed off.
var ErrNotReady = errors.New("a question is neither approved nor left out")

// SignOff returns the exam signed off as of now.
func SignOff(exam Exam) (Exam, error) {
	for _, q := range exam.Questions {
		if !q.Approved && !q.LeftOut {
			return exam, ErrNotReady
		}
	}
	now := time.Now()
	exam.SignedOffAt = &now
	return exam, nil
}

// CanChange reports whether the exam can still be changed at the given time:
// until a day after it is signed off.
func (e Exam) CanChange(at time.Time) bool {
	return e.SignedOffAt == nil || at.Before(e.SignedOffAt.Add(24*time.Hour))
}
