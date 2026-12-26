package prove_test

import (
	"context"
	"errors"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/mock"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// tills is a mock whose method Take has arguments of two types.
type tills struct{ mock.Mock }

func (m *tills) Take(amount uint8, note any) uint8 {
	return m.Called(amount, note).Get(0).(uint8)
}

// expects adds an expectation to m that gives result. Each kind says what it is for.
func (m *tills) expects(kind, amount, result uint8) {
	var call *mock.Call
	switch kind & 7 {
	case 0:
		call = m.On("Take", amount, mock.Anything)
	case 1:
		call = m.On("Take", mock.Anything, "a")
	case 2:
		call = m.On("Take", mock.MatchedBy(func(x uint8) bool { return x > amount }), mock.Anything)
	case 3:
		call = m.On("Take", mock.Anything, mock.MatchedBy(func(x error) bool { return x == nil }))
	case 4:
		call = m.On("Take", mock.AnythingOfType("uint8"), mock.AnythingOfType("string"))
	case 5:
		call = m.On("Take", mock.Anything, mock.AnythingOfType("[]uint8"))
	case 6:
		call = m.On("Give", mock.Anything, mock.Anything)
	default:
		call = m.On("Take", mock.Anything)
	}
	call.Return(result)
	if kind&8 != 0 {
		call.Once()
	}
}

// note returns what a kind of call has for its second argument.
func note(kind uint8) any {
	switch kind & 3 {
	case 0:
		return "a"
	case 1:
		return nil
	case 2:
		return []byte{1}
	}
	return "mock.Anything"
}

// takes returns what m gives, or 99 if it panics.
func (m *tills) takes(amount, kind uint8) (got uint8) {
	defer func() {
		if recover() != nil {
			got = 99
		}
	}()
	return m.Take(amount, note(kind))
}

// expectation is one of plainTills.
type expectation struct {
	kind, amount, result uint8
	used                 bool
}

// allows is what expects says, leaving out how often, as testify's documentation has it.
func (e expectation) allows(amount, kind uint8) (ok, panics bool) {
	switch e.kind & 7 {
	case 0:
		return amount == e.amount, false
	case 1:
		return kind&3 == 0 || kind&3 == 3, false // mock.Anything matches as an argument too
	case 2:
		return amount > e.amount, false
	case 3:
		return kind&3 == 1, false
	case 4:
		return kind&1 == kind>>1&1 && kind&3 != 1, kind&3 == 1
	case 5:
		return kind&3 == 2, kind&3 == 1
	case 7:
		return kind&3 == 3, false // as it does for one that isn't there
	}
	return false, false
}

// TestMocksDoWhatTestifyDoes compares testify's mocks with a few lines that say
// what they do. The proof shows that symex takes the two for the same. The inputs
// have 16 bits, so it is followed by running testify itself on every one.
func TestMocksDoWhatTestifyDoes(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(kinds, calls uint8) {
		es := [2]expectation{{kind: kinds & 15, amount: 1, result: 10}, {kind: kinds >> 4, amount: 2, result: 20}}
		m := &tills{}
		for _, e := range es {
			m.expects(e.kind, e.amount, e.result)
		}
		hangs := false // a mock that panics on nil keeps its lock
		for _, call := range [2]uint8{calls & 15, calls >> 4} {
			amount, kind := call>>2, call&3
			want := uint8(99)
			for i, e := range es {
				ok, panics := e.allows(amount, kind)
				if panics {
					hangs = true
					break
				}
				if ok && !(e.used && e.kind&8 != 0) {
					want, es[i].used = e.result, true
					break
				}
			}
			prove.Given(!hangs)
			prove.Check(m.takes(amount, kind) == want)
		}
	}, prove.Recheck(true))
	require.Len(t, r.logs, 1)
	assert.Contains(t, r.logs[0], "proved for all inputs") // it may not recheck them all
	assert.Empty(t, r.errors)
}

type colleague struct {
	ID    int
	Email string
	Admin bool
}

type people interface {
	Find(ctx context.Context, id int) (*colleague, error)
	Save(ctx context.Context, p colleague) error
}

// mockPeople is as mockery writes it.
type mockPeople struct{ mock.Mock }

func (m *mockPeople) Find(ctx context.Context, id int) (*colleague, error) {
	ret := m.Called(ctx, id)
	if len(ret) == 0 {
		panic("no return value specified for Find")
	}
	var r0 *colleague
	var r1 error
	if returnFunc, ok := ret.Get(0).(func(context.Context, int) (*colleague, error)); ok {
		return returnFunc(ctx, id)
	}
	if returnFunc, ok := ret.Get(0).(func(context.Context, int) *colleague); ok {
		r0 = returnFunc(ctx, id)
	} else if ret.Get(0) != nil {
		r0 = ret.Get(0).(*colleague)
	}
	if returnFunc, ok := ret.Get(1).(func(context.Context, int) error); ok {
		r1 = returnFunc(ctx, id)
	} else {
		r1 = ret.Error(1)
	}
	return r0, r1 //nolint:wrapcheck // as mockery writes it
}

func (m *mockPeople) Save(ctx context.Context, p colleague) error { return m.Called(ctx, p).Error(0) } //nolint:wrapcheck // as mockery writes it

type findCall struct{ *mock.Call }

func (m *mockPeople) expectFind(ctx, id any) *findCall { return &findCall{Call: m.On("Find", ctx, id)} }

func (c *findCall) runAndReturn(run func(context.Context, int) (*colleague, error)) {
	c.Return(run)
}

var (
	errDenied = errors.New("denied")
	errSaving = errors.New("saving")
)

func promote(ctx context.Context, all people, by, id int) error {
	boss, err := all.Find(ctx, by)
	if err != nil {
		return err
	}
	if !boss.Admin {
		return errDenied
	}
	p, err := all.Find(ctx, id)
	if err != nil {
		return err
	}
	p.Admin = true
	return all.Save(ctx, *p)
}

func TestCodeThatUsesAMock(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(boss, p colleague, fails bool) {
		prove.Given(boss.ID != p.ID)
		var saving error
		if fails {
			saving = errSaving
		}
		all := &mockPeople{}
		all.On("Find", mock.Anything, boss.ID).Return(&boss, nil)
		all.On("Find", mock.Anything, p.ID).Return(&p, nil).Once()
		all.On("Save", mock.Anything, colleague{p.ID, p.Email, true}).Return(saving)

		err := promote(context.Background(), all, boss.ID, p.ID)

		if !boss.Admin {
			prove.Check(errors.Is(err, errDenied))
			prove.Check(len(all.Calls) == 1)
			return
		}
		prove.Check(errors.Is(err, saving))
		prove.Check(len(all.Calls) == 3)
	}, prove.MaxLength(4))
	prove.ForAll(r, func(boss colleague, id int, down bool) {
		prove.Given(!boss.Admin)
		all := &mockPeople{}
		all.expectFind(mock.Anything, id).runAndReturn(func(context.Context, int) (*colleague, error) {
			if down {
				return nil, errSaving
			}
			return &boss, nil
		})
		err := promote(context.Background(), all, id, id+1)
		prove.Check(down == errors.Is(err, errSaving))
	}, prove.MaxLength(4))
	prove.ForAll(r, func(ids []int) { // each expectation is made in only some cases
		all := &mockPeople{}
		for _, id := range ids {
			all.On("Find", mock.Anything, id).Return(&colleague{ID: id}, nil)
		}
		for _, id := range ids {
			p, err := all.Find(context.Background(), id)
			prove.Check(err == nil && p.ID == id)
		}
	}, prove.MaxLength(2))
	prove.ForAll(r, func(x uint8) { // what a mock panics with is no function, so On takes it
		m := &tills{}
		why := recovered(func() { m.Take(x, nil) })
		m.On("Take", x, why)
		prove.Check(len(m.ExpectedCalls) == 1)
	})
	prove.ForAll(r, func(x uint8) {
		var m *tills
		prove.Check(recovered(func() { m.Take(x, nil) }) != nil)
		prove.Check(recovered(func() { m.On("Take", x) }) != nil)
	})
	assert.Len(t, r.logs, 5)
	assert.Empty(t, r.errors)
}

func TestCodeThatUsesAMockWrongly(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(boss, p colleague) { // the first On is used for both if the ids are the same
		all := &mockPeople{}
		all.On("Find", mock.Anything, boss.ID).Return(&boss, nil)
		all.On("Find", mock.Anything, p.ID).Return(&p, nil)
		all.On("Save", mock.Anything, mock.Anything).Return(nil)
		_ = promote(context.Background(), all, boss.ID, p.ID)
		prove.Check(!boss.Admin || p.Admin)
	}, prove.MaxLength(4))
	prove.ForAll(r, func(p colleague) {
		all := &mockPeople{}
		all.On("Find", mock.Anything, p.ID).Return(&p, nil)
		prove.Check(promote(context.Background(), all, p.ID, p.ID) != nil)
	}, prove.MaxLength(4))
	prove.ForAll(r, func(x uint8) { // an On with too few arguments
		m := &tills{}
		m.On("Take", mock.Anything).Return(x)
		prove.Check(m.Take(x, "a") == x)
	})
	prove.ForAll(r, func(x uint8) { // testify never gets to the second On
		m := &tills{}
		m.On("Take", mock.Anything, mock.AnythingOfType("string")).Return(x)
		m.On("Take", mock.Anything, mock.Anything).Return(x)
		prove.Check(m.Take(x, nil) == x)
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 4)
	assert.Contains(t, r.errors[0], "fails when boss = {Admin:true}, p = {}")
	assert.Contains(t, r.errors[1], "panics with p = {Admin:true}: mock: Save is called in a way that no On allows")
	assert.Contains(t, r.errors[2], "mock: Take is called in a way that no On allows")
	assert.Contains(t, r.errors[3], "mock: AnythingOfType is given nil")
}

func newMockPeople(t interface {
	mock.TestingT
	Cleanup(f func())
}) *mockPeople {
	m := &mockPeople{}
	m.Test(t)
	t.Cleanup(func() { m.AssertExpectations(t) })
	return m
}

type entry struct {
	Room  int8
	At    time.Time
	Left  *time.Time
	Takes time.Duration
}

type mockDiary struct{ mock.Mock }

func (m *mockDiary) Now() time.Time { return m.Called().Get(0).(time.Time) }

func (m *mockDiary) Remind(at time.Time, before time.Duration) error {
	return m.Called(at, before).Error(0) //nolint:wrapcheck // as mockery writes it
}

func (m *mockDiary) Add(v entry) error { return m.Called(v).Error(0) } //nolint:wrapcheck // as mockery writes it

func remindTomorrow(d *mockDiary, before time.Duration) error {
	return d.Remind(d.Now().Add(24*time.Hour), before)
}

func TestMocksGivenTimes(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(now time.Time, before time.Duration) {
		d := &mockDiary{}
		d.On("Now").Return(now)
		d.On("Remind", now.Add(24*time.Hour), before).Return(errSaving)
		prove.Check(errors.Is(remindTomorrow(d, before), errSaving))
	})
	prove.ForAll(r, func(v entry) {
		d := &mockDiary{}
		d.On("Add", v).Return(nil).Once()
		d.On("Add", mock.AnythingOfType("prove_test.entry")).Return(errSaving)
		prove.Check(d.Add(v) == nil)
		prove.Check(errors.Is(d.Add(v), errSaving))
	})
	prove.ForAll(r, func(at time.Time) { // the same moment, in another zone
		d := &mockDiary{}
		d.On("Remind", mock.MatchedBy(at.Equal), mock.Anything).Return(nil)
		prove.Check(d.Remind(at.UTC(), time.Hour) == nil)
	})
	assert.Empty(t, r.errors)
}

func TestMocksGivenTheWrongTime(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(at time.Time, before time.Duration) { // another moment
		d := &mockDiary{}
		d.On("Remind", at, before).Return(nil)
		prove.Check(d.Remind(at.Add(1), before) == nil)
	})
	prove.ForAll(r, func(at time.Time, before time.Duration) { // another zone
		d := &mockDiary{}
		d.On("Remind", at, before).Return(nil)
		prove.Check(d.Remind(at.UTC(), before) == nil)
	})
	prove.ForAll(r, func(at time.Time, before time.Duration) { // another duration
		d := &mockDiary{}
		d.On("Remind", at, before).Return(nil)
		prove.Check(d.Remind(at, before/time.Second*time.Second) == nil)
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 3)
	for _, text := range r.errors {
		assert.Contains(t, text, "mock: Remind is called in a way that no On allows")
	}
}

type printCounter struct{ n *int }

func (c printCounter) GoString() string { *c.n++; return "" }

// recovered returns what f panics with.
func recovered(f func()) (with any) {
	defer func() { with = recover() }()
	f()
	return nil
}

func TestUsesOfMocksThatAreNotSupported(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	cases := []struct {
		name, reason string
		property     func(testing.TB)
	}{
		{"made with t", "a property that uses t, as a proof works out what the code does without running the test; say what must be true with prove.Check, not t or an assert package, and make a mock with &MockStore{}, not NewMockStore(t)", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := newMockPeople(t)
				prove.Check(all != nil)
			})
		}},
		{"what it says when it fails", "the text of a mock's failure", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := &mockPeople{}
				text, _ := recovered(func() { _ = all.Save(ctx, colleague{}) }).(string)
				prove.Check(text == "")
			})
		}},
		{"comparing what it says", "the text of a mock's failure", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := &mockPeople{}
				prove.Check(recovered(func() { _ = all.Save(ctx, colleague{}) }) != any("Save"))
			})
		}},
		{"a matcher that changes something", "a mock with a mock.MatchedBy function that changes anything", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all, seen := &mockPeople{}, 0
				all.On("Save", mock.Anything, mock.MatchedBy(func(colleague) bool { seen++; return true })).Return(nil)
				prove.Check(all.Save(ctx, colleague{}) == nil && seen == 1)
			})
		}},
		{"an argument that changes something", "a mock with a github.com/lordtatty/proofs/prove_test.printCounter, whose GoString method may change something, panic or never return", func(r testing.TB) {
			prove.ForAll(r, func(x uint8) {
				m, printed := &tills{}, 0
				_ = recovered(func() { m.Take(x, printCounter{&printed}) }) // it is in what m panics with
				prove.Check(printed == 0)
			})
		}},
		{"an argument that panics when printed", "a mock with a github.com/lordtatty/proofs/prove_test.namePanics, whose String method may change something, panic or never return", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				m := &tills{}
				m.On("Take", uint8(1), namePanics(x)).Return(uint8(2))
				prove.Check(m.Take(1, namePanics(x)) == 2) // testify prints both to compare them
			})
		}},
		{"a matcher that panics", "a mock with a mock.MatchedBy function that can panic", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := &mockPeople{}
				all.On("Find", mock.Anything, mock.MatchedBy(func(id int) bool { return 1/id < 2 })).Return(nil, nil)
				_, err := all.Find(ctx, x)
				prove.Check(err == nil)
			})
		}},
		{"a matcher that is nil", "a mock with a mock.MatchedBy function that can panic: nil pointer dereference", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := &mockPeople{}
				var matches func(int) bool
				all.On("Find", mock.Anything, mock.MatchedBy(matches)).Return(nil, nil)
				_, err := all.Find(ctx, x)
				prove.Check(err == nil)
			})
		}},
		{"waiting", "time.Sleep would make a proof wait", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := &mockPeople{}
				all.On("Save", mock.Anything, mock.Anything).Return(nil).After(1 << 40)
				prove.Check(all.Save(ctx, colleague{}) == nil)
			})
		}},
		{"locked for good", "Lock would never return", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				m := &tills{}
				m.On("Take", mock.Anything, mock.AnythingOfType("string")).Return(uint8(1))
				_ = recovered(func() { m.Take(1, nil) }) // testify panics before it unlocks
				prove.Check(m.takes(1, "a"[0]) == 99)
			})
		}},
		{"called by another name", "Called, except as a plain call inside a method of the mock", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				m := &tills{}
				m.On("func1").Return(1)
				prove.Check(func() int { return m.Called().Int(0) }() == 1)
			})
		}},
		{"comparing calls", "comparing what is in a github.com/stretchr/testify/mock.Call", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				a, b := &tills{}, &tills{}
				a.On("Take", 1)
				b.On("Take", 1)
				prove.Check(assert.ObjectsAreEqual(a.ExpectedCalls[0], b.ExpectedCalls[0]))
			})
		}},
		{"IsType", "a mock that expects a mock.IsType", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				m := &tills{}
				m.On("Take", mock.IsType(uint8(1)), mock.Anything).Return(uint8(1))
				prove.Check(m.Take(1, nil) == 1)
			})
		}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			c.property(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "cannot prove: ")
				assert.Contains(t, r.errors[0], c.reason)
			}
		})
	}
}
