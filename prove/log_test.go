package prove_test

import (
	"bytes"
	"errors"
	"fmt"
	"log"
	"os"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// Nothing in this package may call log.SetOutput with anything but a file, as proofs then
// refuse code that writes to the log.

func clampLogged(x int) int {
	if x < 0 {
		log.Printf("WARN: %d is below zero", x)
		return 0
	}
	return x
}

type logOrder struct {
	id    int
	items []string
	notes map[string]int
	err   error
}

type logCode int

func (c logCode) Error() string { return fmt.Sprintf("code %d", int(c)) }

// logCounter is changed by printing it.
type logCounter struct{ times *int }

func (c logCounter) String() string {
	*c.times++
	return "counter"
}

func logAtEnd(x int) (n int) {
	defer log.Println("done with", x)
	return x
}

func logPanicText(x int) (text string) {
	defer func() { text, _ = recover().(string) }()
	log.Panicf("no such order: %d", x)
	return "it went on"
}

func logPanicLine(x bool) (text string) {
	defer func() { text, _ = recover().(string) }()
	log.Panicln("ready:", x)
	return "it went on"
}

func mustBePositive(x int) int {
	if x <= 0 {
		log.Fatalf("%d isn't positive", x)
	}
	return x
}

func TestCodeThatWritesToTheLog(t *testing.T) {
	for name, prove := range map[string]func(*testing.T){
		"a number": func(t *testing.T) {
			prove.ForAll(t, func(x int) { prove.Check(clampLogged(x) >= 0) })
		},
		"structs": func(t *testing.T) {
			prove.ForAll(t, func(o logOrder, p *logOrder) {
				before := o
				log.Printf("%+v %v", o, p)
				log.Print(&o, "\n")
				prove.Check(o.id == before.id && (o.err == nil) == (before.err == nil))
				prove.Check(len(o.items) == len(before.items) && len(o.notes) == len(before.notes))
			}, prove.MaxLength(2))
		},
		"errors": func(t *testing.T) {
			prove.ForAll(t, func(code int, input error) {
				err := fmt.Errorf("handling: %w", errors.Join(input, logCode(code)))
				log.Println("failed:", err, logCode(code), nil)
				prove.Check(err != nil)
			})
		},
		"in defer and as a value": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				write := log.Print
				write(x)
				prove.Check(logAtEnd(x) == x)
			})
		},
		"in goroutines": func(t *testing.T) {
			prove.ForAll(t, func(x, y int) {
				var wg sync.WaitGroup
				a, b := 0, 0
				wg.Go(func() { log.Print(x, &a); a = x })
				wg.Go(func() { log.Print(y); b = y })
				wg.Wait()
				prove.Check(a == x && b == y)
			})
		},
		"a panic that is recovered from": func(t *testing.T) {
			prove.ForAll(t, func(x int8, b bool) {
				prove.Check(logPanicText(int(x)) == fmt.Sprintf("no such order: %d", x))
				prove.Check(logPanicLine(b) == fmt.Sprintln("ready:", b))
			})
		},
		"log.Fatal that nothing reaches": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				prove.Given(x > 0)
				prove.Check(mustBePositive(x) == x)
			})
		},
	} {
		t.Run(name, prove)
	}
}

func TestLogThatMatters(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) { prove.Check(mustBePositive(x) > 0) })
	prove.ForAll(r, func(x int) {
		if x == 3 {
			log.Panic(x)
		}
	})
	prove.ForAll(r, func(x int8) { prove.Check(logPanicText(int(x)) != "no such order: 7") })
	prove.ForAll(r, func(x int) { prove.Check(clampLogged(x) > 0) })
	prove.ForAll(r, func(x int) {
		times := x
		log.Print("so far: ", logCounter{&times})
		prove.Check(times == x)
	})
	prove.ForAll(r, func(x int) {
		all := map[string]any{"x": x}
		all["all"] = all
		log.Println(all)
	})
	prove.ForAll(r, func(x any) { log.Print(x) })

	require.Len(t, r.errors, 7)
	assert.Contains(t, r.errors[0], "log.Fatalf stops the whole program, for example with x = ")
	assert.Contains(t, r.errors[1], "panics with x = 3: log.Panic is called")
	assert.Contains(t, r.errors[2], "fails when x = 7")
	assert.Contains(t, r.errors[3], "fails when x = ")
	assert.Contains(t, r.errors[4], "unsupported: log.Print with a github.com/lordtatty/proofs/prove_test.logCounter, whose String method may change something")
	assert.Contains(t, r.errors[5], "unsupported: log.Println with a value that holds itself")
	assert.Contains(t, r.errors[6], "cannot prove")
}

func TestLogReadsWhatGoroutinesMayChange(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) {
		var wg sync.WaitGroup
		list := []int{1}
		wg.Go(func() { list[0] = x })
		log.Print(list)
		wg.Wait()
	})
	prove.ForAll(r, func(x int) {
		var wg sync.WaitGroup
		o := &logOrder{}
		wg.Go(func() { log.Printf("%+v", o) })
		o.id = x
		wg.Wait()
	})

	require.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], "may be using at the same time")
	assert.Contains(t, r.errors[1], "may be using at the same time")
}

// A recheck runs the property many times, which would fill the output.
func TestRecheckWritesNothingToTheLog(t *testing.T) {
	file, err := os.CreateTemp(t.TempDir(), "log")
	require.NoError(t, err)
	before, _ := log.Writer().(*os.File)
	log.SetOutput(file)
	defer log.SetOutput(before)

	prove.ForAll(t, func(x int8) {
		log.Print("rechecking ", x)
		prove.Check(clampLogged(int(x)) >= 0)
	})
	log.Print("and then")

	written, err := os.ReadFile(file.Name())
	require.NoError(t, err)
	assert.Equal(t, 1, bytes.Count(written, []byte("\n")))
	assert.Contains(t, string(written), "and then")
}
