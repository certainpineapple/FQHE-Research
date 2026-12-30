import FQHEResearch.ChargedB06Translation

/-! The two sides of the rank certificate are independent. A nonzero
minor modulo 199 gives uniqueness. Integer solutions with a diagonal
minor on the remaining coordinates give existence. -/

namespace FQHEResearch.ChargedB06

def getRow (pos data i : ℕ) : Row :=
  let j := atBits 16 pos i
  let n := atBits 16 pos (i+1) - j
  decode n ((data >>> (j*24)) % (1 <<< (n*24)))

def run (test : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => test (start+n) && run test start n

theorem run_iff {test : ℕ → Bool} {start n : ℕ} :
    run test start n = true ↔ ∀ i, start ≤ i → i < start+n → test i = true := by
  induction n with
  | zero => simp only [run, Nat.add_zero]; exact iff_of_true trivial (fun i h h' => by omega)
  | succ n ih =>
    rw [run, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,h'⟩ i hi hi'
      by_cases he : i = start+n
      · exact he.symm ▸ h
      exact h' i hi (by omega)
    · intro h
      exact ⟨h _ (by omega) (by omega), fun i hi hi' => h _ hi (by omega)⟩

theorem run_join {test : ℕ → Bool} {start n m : ℕ} (h : run test start n = true)
    (h' : run test (start+n) m = true) : run test start (n+m) = true := by
  rw [run_iff] at *
  intro i hi hi'
  by_cases he : i < start+n
  · exact h i hi he
  · exact h' i (by omega) (by omega)

structure Data where
  N : ℕ
  f : ℕ
  D : ℕ
  m : ℕ
  r : ℕ
  cols : Table
  rows : Table
  triangular : ℕ → Row
  earlier : ℕ → Row
  pos : ℕ → ℕ
  neg : ℕ → ℕ

namespace Data

variable (d : Data)

def row (i : ℕ) := collect d.cols (d.rows.key i) d.f

def u (i : ℕ) := if i < d.m then pack unitWord (d.triangular i) else 0
def plus (i : ℕ) := if i < d.cols.size then d.pos i else 0
def minus (i : ℕ) := if i < d.cols.size then d.neg i else 0

def bounds (i : ℕ) : Bool :=
  fits d.r 2147483647 (d.pos i) && fits d.r 2147483647 (d.neg i)

def nullRow (i : ℕ) : Bool :=
  total (d.row i) < 65536 && pack d.plus (d.row i) == pack d.minus (d.row i)

def test (i : ℕ) : Bool :=
  d.nullRow i && (if i < d.m then step d.cols.size i d.u (d.row i) (d.earlier i) else true)

def free (i : ℕ) : Bool :=
  let a := d.pos (d.m+i)
  d.neg (d.m+i) == 0 && a != 0 && a == ((a >>> (48*i)) % base) * unitWord i

structure Verified : Prop where
  width : d.cols.size = d.m + d.r
  height : d.m ≤ d.rows.size
  cols : d.cols.check d.N d.f d.D 0 = true
  rows : d.rows.check d.N d.f (d.D-1) 1 = true
  bounds : run d.bounds 0 d.cols.size = true
  free : run d.free 0 d.r = true
  equations : run d.test 0 d.rows.size = true

end Data
end FQHEResearch.ChargedB06
