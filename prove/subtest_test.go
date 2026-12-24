package prove_test

import (
	"os"
	"os/exec"
	"regexp"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

func TestASubtestNamedByItsRowProvesJustThatRow(t *testing.T) {
	names := []string{"first", "second"}
	for i, tt := range []struct {
		name  string
		limit int
		cut   func(int) int
	}{
		{"ten", 10, func(x int) int { return min(x, 10) }},
		{"twenty or so", 20, func(x int) int { return min(x, 20) }},
		{"a/b\t\x00é\xff", 30, func(x int) int { return min(x, 30) }},
		{"", 40, func(x int) int { return min(x, 40) }},
	} {
		limit := tt.limit
		t.Run(tt.name, func(t *testing.T) {
			switch i {
			case 0:
				prove.ForAll(t, func(x int) { prove.Check(limit == 10 && tt.cut(x) <= 10) })
			case 1:
				prove.ForAll(t, func(x int) { prove.Check(limit == 20 && tt.cut(x) <= 20) })
			case 2:
				prove.ForAll(t, func(x int) { prove.Check(limit == 30) })
			case 3:
				prove.ForAll(t, func(x int) { prove.Check(limit == 40) })
			}
			t.Run("inside", func(t *testing.T) {
				t.Parallel()
				if i == 1 {
					prove.ForAll(t, func(x int) { prove.Check(limit == 20) })
				}
			})
		})
	}
	for name, limit := range map[string]int{"a": 1, "b": 2} {
		t.Run(name, func(t *testing.T) {
			if limit == 1 {
				prove.ForAll(t, func(x int) { prove.Check(limit == 1) })
			}
		})
	}
	limits := []int{1, 2}
	for i, name := range names {
		limit := limits[i]
		t.Run(name, func(t *testing.T) {
			if name == "first" {
				prove.ForAll(t, func(x int) { prove.Check(limit == 1) })
			}
		})
	}
}

type numbered struct {
	name string
	n    int
}

// TestRowsThatFail is run by TestOnlyRowsThatCantBeRunningAreLeftOut, in a
// process of its own. A proof on row 2 always claims something that is only true
// of row 1.
func TestRowsThatFail(t *testing.T) {
	if os.Getenv("PROOFS_ROWS_THAT_FAIL") == "" {
		t.Skip("only for TestOnlyRowsThatCantBeRunningAreLeftOut")
	}
	t.Run("named apart", func(t *testing.T) {
		for _, tt := range []numbered{{"one", 1}, {"two", 2}} {
			t.Run(tt.name, func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
	t.Run("same name", func(t *testing.T) {
		for _, tt := range []numbered{{"one", 1}, {"one", 2}} {
			t.Run(tt.name, func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
	t.Run("named like a repeat", func(t *testing.T) {
		for _, tt := range []numbered{{"a", 1}, {"a", 2}, {"a#01", 1}} {
			t.Run(tt.name, func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
	t.Run("shown the same", func(t *testing.T) {
		for _, tt := range []numbered{{"a_b", 1}, {"a b", 2}} {
			t.Run(tt.name, func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
	t.Run("ends the same", func(t *testing.T) {
		for _, tt := range []numbered{{"b", 1}, {"a/b", 2}} {
			t.Run(tt.name, func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
	t.Run("another table's name", func(t *testing.T) {
		names := []string{"one", "two"}
		for i, tt := range []numbered{{"one", 1}, {"two", 2}} {
			t.Run(names[1-i], func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
	t.Run("run twice", func(t *testing.T) {
		for _, tt := range []numbered{{"one", 1}, {"two", 2}} {
			check := func(t *testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			}
			if tt.n == 2 {
				t.Run("one", check)
			}
			t.Run(tt.name, check)
		}
	})
	t.Run("one", func(t *testing.T) {
		for _, tt := range []numbered{{"one", 1}, {"two", 2}} {
			t.Run(tt.name, func(*testing.T) {
				prove.ForAll(t, func(x int) { prove.Check(tt.n == 1) })
			})
		}
	})
}

func TestOnlyRowsThatCantBeRunningAreLeftOut(t *testing.T) {
	cmd := exec.Command(os.Args[0], "-test.run=^TestRowsThatFail$", "-test.v")
	cmd.Env = append(os.Environ(), "PROOFS_ROWS_THAT_FAIL=1")
	out, err := cmd.CombinedOutput()
	require.Error(t, err)
	var passed []string
	for _, line := range regexp.MustCompile(`--- PASS: TestRowsThatFail/(\S+)`).FindAllStringSubmatch(string(out), -1) {
		passed = append(passed, line[1])
	}
	// The last two fail the test around them.
	assert.Equal(t, []string{"named_apart/one", "named_like_a_repeat/a#01#01", "ends_the_same/b", "one/one", "one/two"}, passed, "%s", out)
	assert.Equal(t, 9, strings.Count(string(out), "fails when x = 0"), "%s", out) // each proof on row 2
}
