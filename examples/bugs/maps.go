package bugs

// Visits counts visits to each page. Its zero value is ready to use, or
// should be: Add panics, as the map is nil.
type Visits struct{ Pages map[int]int }

func (v *Visits) Add(page int) { v.Pages[page]++ }

func (v *Visits) AddFixed(page int) {
	if v.Pages == nil {
		v.Pages = map[int]int{}
	}
	v.Pages[page]++
}

// Price says that anything it doesn't know is free.
func Price(prices map[int]int, item int) (price int, known bool) {
	return prices[item], true
}

func PriceFixed(prices map[int]int, item int) (price int, known bool) {
	price, known = prices[item]
	return price, known
}

// Winner picks whichever of the players with the highest score comes last,
// and Go visits a map in a different order each time.
func Winner(scores map[int]int) (winner int) {
	best := -1
	for player, score := range scores {
		if score >= best {
			winner, best = player, score
		}
	}
	return winner
}

func WinnerFixed(scores map[int]int) (winner int) {
	best := -1
	for player, score := range scores {
		if score > best || score == best && player < winner {
			winner, best = player, score
		}
	}
	return winner
}
