package verdict

import (
	"reflect"
	"time"

	"github.com/lordtatty/proofs/internal/symex"
)

// ComparedWithGo is what Of first does if CompareWithGo is set, which a test can't
// set while others run.
func ComparedWithGo(prop reflect.Value, tr *symex.Translation, deadline time.Time) (wrong Verdict, found bool) {
	return question{tr: tr, deadline: deadline}.comparedWithGo(prop)
}
