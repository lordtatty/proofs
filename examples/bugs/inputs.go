package bugs

// Wallet holds some money.
type Wallet struct{ Coins uint8 }

// Coins panics for a nil wallet.
func Coins(w *Wallet) uint8 { return w.Coins }

func CoinsFixed(w *Wallet) uint8 {
	if w == nil {
		return 0
	}
	return w.Coins
}

// Give makes coins out of nothing when both wallets are the same one.
func Give(from, to *Wallet, coins uint8) {
	left, total := from.Coins-coins, to.Coins+coins
	from.Coins = left
	to.Coins = total
}

func GiveFixed(from, to *Wallet, coins uint8) {
	from.Coins -= coins
	to.Coins += coins
}

// Report reads the text of an error that may be nil.
func Report(err error) string { return "failed: " + err.Error() }

func ReportFixed(err error) string {
	if err == nil {
		return "done"
	}
	return "failed: " + err.Error()
}

// Parcel gives the wrong size for a weight right at a limit.
func Parcel(grams uint16) string {
	switch {
	case grams < 100:
		return "letter"
	case grams < 2000:
		return "small"
	}
	return "large"
}

func ParcelFixed(grams uint16) string {
	switch {
	case grams <= 100:
		return "letter"
	case grams <= 2000:
		return "small"
	}
	return "large"
}
