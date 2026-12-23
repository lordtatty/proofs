package bugs

import "sort"

// LastFew panics if there are fewer than n items.
func LastFew(items []int, n uint) []int { return items[len(items)-int(n):] }

func LastFewFixed(items []int, n uint) []int {
	if n >= uint(len(items)) {
		return items
	}
	return items[len(items)-int(n):]
}

// Sum reads past the end.
func Sum(items []int8) (sum int) {
	for i := 0; i <= len(items); i++ {
		sum += int(items[i])
	}
	return sum
}

func SumFixed(items []int8) (sum int) {
	for _, item := range items {
		sum += int(item)
	}
	return sum
}

// Find searches a sorted list, but never looks at the last item left.
func Find(sorted []int, want int) int {
	lo, hi := 0, len(sorted)-1
	for lo < hi {
		mid := lo + (hi-lo)/2
		switch {
		case sorted[mid] == want:
			return mid
		case sorted[mid] < want:
			lo = mid + 1
		default:
			hi = mid - 1
		}
	}
	return -1
}

func FindFixed(sorted []int, want int) int {
	lo, hi := 0, len(sorted)-1
	for lo <= hi {
		mid := lo + (hi-lo)/2
		switch {
		case sorted[mid] == want:
			return mid
		case sorted[mid] < want:
			lo = mid + 1
		default:
			hi = mid - 1
		}
	}
	return -1
}

// WithEach returns base with each of a and b added, but both may share the
// same memory, so that b overwrites a.
func WithEach(base []int, a, b int) (withA, withB []int) {
	return append(base, a), append(base, b)
}

func WithEachFixed(base []int, a, b int) (withA, withB []int) {
	return append(base[:len(base):len(base)], a), append(base[:len(base):len(base)], b)
}

// Without removes every unwanted item, but skips the one after each.
func Without(items []int, unwanted int) []int {
	for i := 0; i < len(items); i++ {
		if items[i] == unwanted {
			items = append(items[:i], items[i+1:]...)
		}
	}
	return items
}

func WithoutFixed(items []int, unwanted int) []int {
	kept := items[:0]
	for _, item := range items {
		if item != unwanted {
			kept = append(kept, item)
		}
	}
	return kept
}

type Account struct{ Balance int }

// PayInterest changes a copy of each account.
func PayInterest(accounts []Account, interest int) {
	for _, a := range accounts {
		a.Balance += interest
	}
}

func PayInterestFixed(accounts []Account, interest int) {
	for i := range accounts {
		accounts[i].Balance += interest
	}
}

// Largest is 0 if every item is negative.
func Largest(items []int) (largest int) {
	for _, item := range items {
		largest = max(largest, item)
	}
	return largest
}

func LargestFixed(items []int) int {
	largest := items[0]
	for _, item := range items[1:] {
		largest = max(largest, item)
	}
	return largest
}

// Pairs loses the last item of an odd number of them.
func Pairs(items []int) (pairs [][]int) {
	for i := 0; i+2 <= len(items); i += 2 {
		pairs = append(pairs, items[i:i+2])
	}
	return pairs
}

func PairsFixed(items []int) (pairs [][]int) {
	for i := 0; i < len(items); i += 2 {
		pairs = append(pairs, items[i:min(i+2, len(items))])
	}
	return pairs
}

// Doubled appends to a slice that already has len(items) zeros in it.
func Doubled(items []int) []int {
	doubled := make([]int, len(items))
	for _, item := range items {
		doubled = append(doubled, item*2)
	}
	return doubled
}

func DoubledFixed(items []int) []int {
	doubled := make([]int, 0, len(items))
	for _, item := range items {
		doubled = append(doubled, item*2)
	}
	return doubled
}

// Team lets anyone who asks for its members change them.
type Team struct{ members []string }

func NewTeam(members ...string) *Team { return &Team{members: members} }

func (t *Team) Members() []string { return t.members }

func (t *Team) MembersFixed() []string { return append([]string(nil), t.members...) }

// Ascending compares the wrong way round, so the largest item comes first.
func Ascending(items []int8) {
	sort.Slice(items, func(i, j int) bool { return items[i] > items[j] })
}

func AscendingFixed(items []int8) {
	sort.Slice(items, func(i, j int) bool { return items[i] < items[j] })
}

// ByScore sorts ids by the score each has in scores, but the scores stay
// where they are while the ids move, so less compares the wrong ones.
func ByScore(ids, scores []int8) {
	sort.Slice(ids, func(i, j int) bool { return scores[i] < scores[j] })
}

func ByScoreFixed(ids, scores []int8) {
	order := make([]int, len(ids))
	for i := range order {
		order[i] = i
	}
	sort.Slice(order, func(a, b int) bool { return scores[order[a]] < scores[order[b]] })
	sortedIDs, sortedScores := make([]int8, len(ids)), make([]int8, len(ids))
	for k, i := range order {
		sortedIDs[k], sortedScores[k] = ids[i], scores[i]
	}
	copy(ids, sortedIDs)
	copy(scores, sortedScores)
}
