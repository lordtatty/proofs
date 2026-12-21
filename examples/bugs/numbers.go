// Package bugs is a collection of classic Go bugs. Each has a wrong function
// and a right one, named with Fixed at the end.
package bugs

import (
	"math"
	"time"
)

// Midpoint overflows when lo and hi are large.
func Midpoint(lo, hi int) int { return (lo + hi) / 2 }

func MidpointFixed(lo, hi int) int { return lo + (hi-lo)/2 }

// Compare overflows when a and b are far apart.
func Compare(a, b int) int { return a - b }

func CompareFixed(a, b int) int {
	switch {
	case a < b:
		return -1
	case a > b:
		return 1
	}
	return 0
}

// IsOdd is wrong for negative numbers, as -3%2 is -1.
func IsOdd(n int) bool { return n%2 == 1 }

func IsOddFixed(n int) bool { return n%2 != 0 }

// Port cuts n down to 16 bits before checking it, so 65616 becomes port 80.
func Port(n int) (port uint16, ok bool) {
	port = uint16(n)
	return port, port > 0
}

func PortFixed(n int) (port uint16, ok bool) {
	if n <= 0 || n > 65535 {
		return 0, false
	}
	return uint16(n), true
}

// Previous returns the place before i on a ring of n, but gives -1 for 0.
func Previous(i, n int) int { return (i - 1) % n }

func PreviousFixed(i, n int) int { return (i - 1 + n) % n }

// HasRoom is always true once used is past capacity, as uints wrap round.
func HasRoom(capacity, used uint) bool { return capacity-used > 0 }

func HasRoomFixed(capacity, used uint) bool { return used < capacity }

// Percent divides too early, so it is 0 for anything less than the whole.
func Percent(part, whole int32) int64 { return int64(part/whole) * 100 }

func PercentFixed(part, whole int32) int64 { return int64(part) * 100 / int64(whole) }

// Pages counts one page too many when the last one is full.
func Pages(items, perPage uint32) uint32 { return items/perPage + 1 }

func PagesFixed(items, perPage uint32) uint32 {
	pages := items / perPage
	if items%perPage != 0 {
		pages++
	}
	return pages
}

// Backoff doubles the wait after each attempt, until it overflows.
func Backoff(attempt uint8) time.Duration { return 100 * time.Millisecond << attempt }

func BackoffFixed(attempt uint8) time.Duration {
	return 100 * time.Millisecond << min(attempt, 8)
}

// SumTo never ends for 255, as i can't get past it.
func SumTo(last uint8) (sum int) {
	for i := uint8(0); i <= last; i++ {
		sum += int(i)
	}
	return sum
}

func SumToFixed(last uint8) (sum int) {
	for i := range int(last) + 1 {
		sum += i
	}
	return sum
}

// IsLeap forgets that every 400th year is a leap year.
func IsLeap(year uint16) bool { return year%4 == 0 && year%100 != 0 }

func IsLeapFixed(year uint16) bool { return year%4 == 0 && (year%100 != 0 || year%400 == 0) }

var discount = 10

// Discounted goes below zero for the cheapest prices.
func Discounted(price uint8) int { return int(price) - discount }

func DiscountedFixed(price uint8) int { return max(int(price)-discount, 0) }

// Pence drops a penny when pounds*100 comes out just below a whole number, as
// 0.29*100 does.
func Pence(pounds float64) int { return int(pounds * 100) }

func PenceFixed(pounds float64) int { return int(math.Round(pounds * 100)) }

// HasChanged is always true for NaN, which isn't equal to itself.
func HasChanged(before, after float64) bool { return before != after }

func HasChangedFixed(before, after float64) bool {
	return before != after && !(math.IsNaN(before) && math.IsNaN(after))
}

// Hours divides whole numbers, which loses the minutes.
func Hours(minutes uint16) float64 { return float64(minutes / 60) }

func HoursFixed(minutes uint16) float64 { return float64(minutes) / 60 }
