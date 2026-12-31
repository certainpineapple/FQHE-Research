import Mathlib.Data.Nat.Choose.Basic

/-! Eight-electron projection, X.22. The first ten rows are the four
and six ordinary orbitals. The remaining bits label orbitals in one
chosen higher shell. -/

namespace FQHEResearch.ChargedB09

def level (k r : ℕ) := if r < 4 then 0 else if r < 10 then 1 else k
def orbit (r : ℕ) := if r < 4 then r else if r < 10 then r - 4 else r - 10

def fall (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (n-m) * fall n m

def coeff (l i t : ℕ) : ℤ :=
  ((List.range (l+1)).map fun j =>
    (-1 : ℤ)^j * (l.choose j * fall i j * fall (14+j-l) j *
      fall t (l-j) * fall (3+2*l-j) (l-j) : ℕ)).sum

/-- One entry in the simultaneous expansion of the two Vandermonde
determinants and the Slater determinant, with its signed coefficient.
The three bit fields have widths 8, 8 and 24. -/
abbrev Term := ℕ × ℤ

def entries (k e r : ℕ) : List Term :=
  let l := level k r
  let i := orbit r
  let t := e+l-i
  if e+l < i || t > 14 then [] else
  let c := coeff l i t
  if c == 0 then [] else
  (List.range 8).filterMap fun x =>
    if x ≤ t && t-x < 8 then
      some ((1 <<< x) + (1 <<< (8+t-x)) + (1 <<< (16+r)), c)
    else none

def column (k e : ℕ) (high : Bool) : List Term :=
  let rows := if high then List.range' 10 (4+2*k) else List.range 10
  rows.flatMap (entries k e)

/-- Parity of the number of set bits above each bit, up to width 64. -/
def above (x : ℕ) : ℕ :=
  let x := x ^^^ (x >>> 1)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 16)
  (x ^^^ (x >>> 32)) >>> 1

/-- Remove contributions across field boundaries. -/
def inversions (a b : ℕ) : ℕ :=
  let z := (above (a % 256) % 256) +
           ((above ((a >>> 8) % 256) % 256) <<< 8) +
           (above (a >>> 16) <<< 16)
  let x := z &&& b
  (x ^^^ above x) % 2

def productTerm (a b : Term) : Term :=
  let c := a.2 * b.2
  (a.1 + b.1, if inversions a.1 b.1 == 0 then c else -c)

def wedge (a b : List Term) : List Term :=
  a.flatMap fun t => b.filterMap fun u =>
    if t.1 &&& u.1 == 0 then some (productTerm t u) else none

end FQHEResearch.ChargedB09
