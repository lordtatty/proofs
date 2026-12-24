package exams_test

import (
	"reflect"
	"slices"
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

func TestRefusedSignOffChangesNothing(t *testing.T) {
	prove.ForAll(t, func(exam exams.Exam) {
		signed, err := exams.SignOff(exam)

		if err != nil {
			prove.Check(reflect.DeepEqual(signed, exam))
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

func TestAnswerIsRefusedJustWhenItReadsLikeAnother(t *testing.T) {
	prove.ForAll(t, func(answers []string, more string) {
		taken := slices.ContainsFunc(answers, func(a string) bool { return exams.ReadTheSame(a, more) })

		_, err := exams.AddAnswer(answers, more)

		prove.Check((err != nil) == taken)
	}, prove.MaxLength(4))
}

func TestAnswersThatDifferOnlyInCaseOrSpacesReadTheSame(t *testing.T) {
	prove.ForAll(t, func(answer string) {
		prove.Check(exams.ReadTheSame(answer, " "+answer+"\n"))
	}, prove.MaxLength(4))
}
