//go:build !amd64 || amd64.v3

package prove

// mayFuse is whether the compiler may turn x*y + z into one instruction that
// rounds once.
const mayFuse = true
