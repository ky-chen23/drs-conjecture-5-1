import Mathlib.Data.Int.Init

namespace DrsConjecture

/-- Fast single-pass parser from a whitespace-separated integer string literal to `Array ℤ`.
Allows large certificate matrices and weight arrays to elaborate as a single AST string literal node
while the certificate checker verifies the decoded entries. -/
def parseIntArray (s : String) : Array ℤ :=
  let (out, cur, sign, inNum) :=
    s.foldl
      (fun (acc, cur, sign, inNum) c =>
        if c == '-' then
          (acc, cur, -1, true)
        else if '0' ≤ c ∧ c ≤ '9' then
          (acc, cur * 10 + ((c.toNat - '0'.toNat : ℕ) : ℤ), sign, true)
        else if inNum then
          (acc.push (sign * cur), 0, 1, false)
        else
          (acc, 0, 1, false))
      (Array.empty, (0 : ℤ), (1 : ℤ), false)
  if inNum then out.push (sign * cur) else out

/-- Expand the index/value pairs of a sparse integer table. -/
def parseSparseIntArray (size : ℕ) (s : String) : Array ℤ := Id.run do
  let pairs := parseIntArray s
  let mut out := Array.replicate size (0 : ℤ)
  for k in [:pairs.size / 2] do
    out := out.setIfInBounds (pairs[2*k]!.toNat) pairs[2*k+1]!
  return out

end DrsConjecture
