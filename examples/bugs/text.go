package bugs

import (
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// Shorten cuts text to max bytes, which may be halfway through a character.
func Shorten(text string, limit int) string {
	if len(text) <= limit {
		return text
	}
	return text[:limit]
}

func ShortenFixed(text string, limit int) string {
	if len(text) <= limit {
		return text
	}
	end := 0
	for i := range text {
		if i <= limit {
			end = i
		}
	}
	return text[:end]
}

// WithoutTag removes any of the letters i, d and "-" from the start of name,
// rather than the tag "id-".
func WithoutTag(name string) string { return strings.TrimLeft(name, "id-") }

func WithoutTagFixed(name string) string { return strings.TrimPrefix(name, "id-") }

// Key makes the same key for ("ab", "c") and ("a", "bc").
func Key(user, item string) string { return user + item }

type UserItem struct{ User, Item string }

func KeyFixed(user, item string) UserItem { return UserItem{user, item} }

// Label makes the same label for ("a-", "b") and ("a", "-b").
func Label(user, item string) string { return fmt.Sprintf("%s-%s", user, item) }

func LabelFixed(user, item string) string { return fmt.Sprintf("%d:%s-%s", len(user), user, item) }

// IsVowel only knows about u, as Go's cases don't fall through.
func IsVowel(letter byte) bool {
	switch letter {
	case 'a':
	case 'e':
	case 'i':
	case 'o':
	case 'u':
		return true
	}
	return false
}

func IsVowelFixed(letter byte) bool {
	switch letter {
	case 'a', 'e', 'i', 'o', 'u':
		return true
	}
	return false
}

// FirstWord forgets that text may have no words.
func FirstWord(text string) string { return strings.Fields(text)[0] }

func FirstWordFixed(text string) string {
	words := strings.Fields(text)
	if len(words) == 0 {
		return ""
	}
	return words[0]
}

// IsBlank only knows about empty text, not spaces.
func IsBlank(text string) bool { return text == "" }

func IsBlankFixed(text string) bool { return strings.TrimSpace(text) == "" }

// Clean keeps bytes that aren't valid text.
func Clean(text string) string { return text }

func CleanFixed(text string) string {
	if !utf8.ValidString(text) {
		return ""
	}
	return text
}

// Quantity lets negative numbers through, as they are numbers too.
func Quantity(text string) (int, bool) {
	n, err := strconv.Atoi(text)
	return n, err == nil
}

func QuantityFixed(text string) (int, bool) {
	n, err := strconv.Atoi(text)
	if err != nil || n < 0 {
		return 0, false
	}
	return n, true
}

// InFolder only looks for ".." at the start of path.
func InFolder(path string) bool { return !strings.HasPrefix(path, "..") }

func InFolderFixed(path string) bool { return !strings.Contains(path, "..") }

// Value forgets that pair may have no "=" to split at.
func Value(pair string) string { return strings.Split(pair, "=")[1] }

func ValueFixed(pair string) string {
	_, value, _ := strings.Cut(pair, "=")
	return value
}

// IsYes doesn't expect a capital.
func IsYes(answer string) bool { return answer == "y" }

func IsYesFixed(answer string) bool { return strings.ToLower(answer) == "y" }

// List puts a comma after the last item too.
func List(items ...string) string {
	var list strings.Builder
	for _, item := range items {
		list.WriteString(item + ",")
	}
	return list.String()
}

func ListFixed(items ...string) string {
	var list strings.Builder
	for i, item := range items {
		if i > 0 {
			list.WriteString(",")
		}
		list.WriteString(item)
	}
	return list.String()
}

// Initial takes the first byte, which may be only part of a letter.
func Initial(name string) string {
	if name == "" {
		return ""
	}
	return name[:1]
}

func InitialFixed(name string) string {
	for _, letter := range name {
		return string(letter)
	}
	return ""
}
