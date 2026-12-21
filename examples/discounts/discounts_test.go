package discounts_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/discounts"
)

func TestBestIsNeverMoreThanThePriceOrAnyOffer(t *testing.T) {
	provably.ForAll(t, func(price, amount, minimum int) bool {
		sale := discounts.PercentOff(20)
		voucher := discounts.MoneyOff(amount, minimum)

		best := discounts.Best(price, sale, voucher)
		return best <= price && best <= sale(price) && best <= voucher(price)
	})
}

func TestVoucherNeverGoesBelowZero(t *testing.T) {
	const most = 500_00
	isAllowed := func(amount, minimum int) bool {
		return amount >= 0 && amount <= most && amount <= minimum
	}
	provably.ForAll(t, func(price, amount, minimum int) bool {
		provably.Given(price >= 0 && isAllowed(amount, minimum))

		return discounts.Best(price, discounts.MoneyOff(amount, minimum)) >= 0
	})
}
