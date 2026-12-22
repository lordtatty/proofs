// Package names shows strings: checking and tidying user names.
package names

// Valid reports whether name is 1 to 6 lower-case letters or digits,
// starting with a letter.
func Valid(name string) bool {
	if len(name) == 0 || len(name) > 6 || !isLetter(name[0]) {
		return false
	}
	for i := range len(name) {
		if !isLetter(name[i]) && !isDigit(name[i]) {
			return false
		}
	}
	return true
}

func isLetter(c byte) bool { return c >= 'a' && c <= 'z' }
func isDigit(c byte) bool  { return c >= '0' && c <= '9' }

// Lower returns s with the letters A to Z in lower case.
func Lower(s string) string {
	out := []byte(s)
	for i, c := range out {
		if c >= 'A' && c <= 'Z' {
			out[i] = c + ('a' - 'A')
		}
	}
	return string(out)
}

// Shorten returns at most the first max bytes of s.
func Shorten(s string, limit int) string {
	if len(s) <= limit {
		return s
	}
	return s[:limit]
}

// Readable reports whether s has no broken characters.
func Readable(s string) bool {
	for _, r := range s {
		if r == '\uFFFD' {
			return false
		}
	}
	return true
}
