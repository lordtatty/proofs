package verdict

import (
	"io"
	"log"
	"sync"
)

// hush makes the standard logger of package log write nothing until the function it
// returns is called, so that running a property on many inputs doesn't fill the test's
// output. Proofs that run at once can overlap.
func hush() (end func()) {
	hushed.Lock()
	defer hushed.Unlock()
	if hushed.times == 0 {
		hushed.from = log.Writer()
		log.SetOutput(nowhere{})
	}
	hushed.times++
	return func() {
		hushed.Lock()
		defer hushed.Unlock()
		hushed.times--
		if hushed.times == 0 {
			log.SetOutput(hushed.from)
		}
	}
}

var hushed struct {
	sync.Mutex
	times int       // how many calls to hush haven't ended
	from  io.Writer // where the log went before
}

// nowhere is io.Discard under another name. Given that one, package log wouldn't print
// what it is given at all, and a recheck is there to see whether that goes wrong.
type nowhere struct{}

func (nowhere) Write(p []byte) (int, error) { return len(p), nil }
