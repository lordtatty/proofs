package exams_test

import (
	"testing"
	"time"

	"github.com/lordtatty/proofs/examples/exams"
	"github.com/lordtatty/proofs/prove"
)

func TestSignedOffExamHasNoUndecidedQuestions(t *testing.T) {
	prove.ForAll(t, func(exam exams.Exam) {
		signed, err := exams.SignOff(exam)

		if err == nil {
			prove.Check(signed.SignedOffAt != nil)
			for _, q := range signed.Questions {
				prove.Check(q.Approved || q.LeftOut)
			}
		}
	}, prove.MaxLength(5))
}

func TestRefusedSignOffLeavesTheTimeAlone(t *testing.T) {
	prove.ForAll(t, func(exam exams.Exam) {
		signed, err := exams.SignOff(exam)

		if err != nil {
			prove.Check(signed.SignedOffAt == exam.SignedOffAt)
		}
	}, prove.MaxLength(5))
}

func TestExamThatCannotChangeNeverCanAgain(t *testing.T) {
	prove.ForAll(t, func(exam exams.Exam, at, later time.Time) {
		at, later = at.Round(0), later.Round(0) // compare by the time of day
		prove.Given(!later.Before(at))

		if !exam.CanChange(at) {
			prove.Check(!exam.CanChange(later))
		}
	}, prove.MaxLength(1))
}
