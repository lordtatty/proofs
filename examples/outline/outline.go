// Package outline shows a type that contains itself by way of a slice, as trees
// that come from JSON do: the sections of an exam paper.
package outline

// Section is a part of a paper, with its own marks and any smaller sections.
type Section struct {
	Title    string    `json:"title"`
	Marks    uint8     `json:"marks"`
	Sections []Section `json:"sections"`
}

// Total returns the marks for s and everything in it.
func (s Section) Total() int {
	total := int(s.Marks)
	for _, inner := range s.Sections {
		total += inner.Total()
	}
	return total
}

// Titles lists the title of s and of everything in it, in reading order.
func (s Section) Titles() []string {
	titles := []string{s.Title}
	for _, inner := range s.Sections {
		titles = append(titles, inner.Titles()...)
	}
	return titles
}

// WithoutUnmarked returns s without the sections in it that have no marks. It
// leaves s as it was.
func (s Section) WithoutUnmarked() Section {
	var kept []Section
	for _, inner := range s.Sections {
		if inner.Total() > 0 {
			kept = append(kept, inner.WithoutUnmarked())
		}
	}
	s.Sections = kept
	return s
}
