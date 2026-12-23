package prove_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// Package coversample marks the lines that running its properties on every input
// doesn't reach.
func TestCoverageCountsWhatAProofReaches(t *testing.T) {
	profile := filepath.Join(t.TempDir(), "cover.out")
	out, err := exec.Command("go", "test", "-count=1", "-coverprofile="+profile, "../internal/coversample").CombinedOutput()
	require.NoError(t, err, "%s", out)

	source, err := os.ReadFile("../internal/coversample/sample.go")
	require.NoError(t, err)
	lines := strings.Split(string(source), "\n")
	isMarked := func(line int) bool { return strings.HasSuffix(lines[line-1], "// not reached") }
	var want, missed []int
	for line := 1; line <= len(lines); line++ {
		if isMarked(line) {
			want = append(want, line)
		}
	}
	blocks, err := os.ReadFile(profile)
	require.NoError(t, err)
	for block := range strings.Lines(string(blocks)) {
		_, at, _ := strings.Cut(block, "sample.go:")
		var from, fromCol, to, toCol, statements, runs int
		if n, _ := fmt.Sscanf(at, "%d.%d,%d.%d %d %d", &from, &fromCol, &to, &toCol, &statements, &runs); n < 6 || runs > 0 {
			continue
		}
		// Some versions of Go start a block at the line of its brace, others at
		// the line after.
		line := from
		for line < to && !isMarked(line) {
			line++
		}
		missed = append(missed, line)
	}
	assert.NotEmpty(t, want)
	assert.ElementsMatch(t, want, missed)
}
