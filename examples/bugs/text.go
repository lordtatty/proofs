package bugs

import "strings"

// Shorten cuts text to max bytes, which may be halfway through a character.
func Shorten(text string, max int) string {
	if len(text) <= max {
		return text
	}
	return text[:max]
}

func ShortenFixed(text string, max int) string {
	if len(text) <= max {
		return text
	}
	end := 0
	for i := range text {
		if i <= max {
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
