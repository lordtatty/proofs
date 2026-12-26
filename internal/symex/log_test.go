package symex_test

import (
	"fmt"
	"path"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/symex"
)

func TestLogThatGoesToAFileIsFollowed(t *testing.T) {
	t.Parallel()
	for name, more := range map[string]string{
		"nothing moves it":  ``,
		"to another stream": `func Setup() { log.SetOutput(os.Stdout) }`,
		"to a file":         `func Setup(name string) { f, _ := os.Create(name); defer log.SetOutput(f) }`,
		"to nowhere":        `func Setup() { log.SetOutput(io.Discard) }`,
		"with a prefix":     `func Setup() { log.SetPrefix("shop: "); log.SetFlags(log.Lshortfile) }`,
		"another logger":    `func Setup(w io.Writer) *log.Logger { l := log.New(w, "", 0); l.SetOutput(w); return l }`,
		"slog is only used": `func Setup() { slog.Info("starting") }`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			_, err := symex.Translate(logged(t, more), symex.Options{})
			assert.NoError(t, err)
		})
	}
}

// What is written to the log may then change what the code does, or stop it.
func TestLogThatCodeMayReadIsUnsupported(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ more, by string }{
		"to a buffer":               {`func Setup(b *bytes.Buffer) { log.SetOutput(b) }`, "log.SetOutput"},
		"to any writer":             {`func Setup(w io.Writer) { log.SetOutput(w) }`, "log.SetOutput"},
		"in a function literal":     {`var Setup = func(w io.Writer) { func() { log.SetOutput(w) }() }`, "log.SetOutput"},
		"in a method":               {`type T struct{ io.Writer }; func (t T) setup() { go log.SetOutput(t) }`, "log.SetOutput"},
		"in a generic function":     {`func Setup[W io.Writer](w W) { log.SetOutput(w) }`, "log.SetOutput"},
		"through a variable":        {`func Setup(w io.Writer) { set := log.SetOutput; set(w) }`, "log.SetOutput"},
		"handed over":               {`func with(set func(io.Writer), w io.Writer) { set(w) }; func Setup() { with(log.SetOutput, os.Stderr) }`, "log.SetOutput"},
		"before the program starts": {`var _ = func() int { log.SetOutput(new(bytes.Buffer)); return 0 }()`, "log.SetOutput"},
		"in place of io.Discard":    {`func Setup(w io.Writer) { io.Discard = w; log.SetOutput(io.Discard) }`, "log.SetOutput"},
		"through the logger itself": {`func Setup(w io.Writer) { log.Default().SetOutput(w) }`, "log.Default"},
		"through slog":              {`func Setup(h slog.Handler) { slog.SetDefault(slog.New(h)) }`, "slog.SetDefault"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			_, err := symex.Translate(logged(t, c.more), symex.Options{})
			require.Error(t, err)
			assert.Contains(t, err.Error(), "unsupported: log.Printf, as "+c.by+" may send what it writes to code that does something with it")
		})
	}
}

// logged returns a function that writes to the log, in a program that has more in it too.
func logged(t *testing.T, more string) *ssa.Function {
	t.Helper()
	src := "package p\n\nimport (\n\t\"log\"\n"
	for _, name := range []string{"bytes", "io", "log/slog", "os"} {
		if strings.Contains(more, path.Base(name)+".") {
			src += fmt.Sprintf("\t%q\n", name)
		}
	}
	return loadWithSource(t, src+`)

func Clamp(x int) int {
	if x < 0 {
		log.Printf("WARN: %d is below zero", x)
		return 0
	}
	return x
}

`+strings.ReplaceAll(more, "; ", "\n")).Func("Clamp")
}
