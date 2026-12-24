package outline_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/outline"
	"github.com/lordtatty/proofs/prove"
)

func TestLeavingOutUnmarkedSectionsKeepsTheTotal(t *testing.T) {
	prove.ForAll(t, func(paper outline.Section) {
		before := paper.Total()

		short := paper.WithoutUnmarked()

		prove.Check(short.Total() == before)
		prove.Check(paper.Total() == before)
	}, prove.MaxLength(2))
}

func TestTitlesStartWithTheSectionsOwn(t *testing.T) {
	prove.ForAll(t, func(paper outline.Section) {
		titles := paper.Titles()

		prove.Check(titles[0] == paper.Title)
		prove.Check(len(titles) > len(paper.Sections))
	}, prove.MaxLength(3))
}
