import FQHEResearch.ChargedB06Digits

/-! Sparse integer equations, with index first. Products are evaluated on
the whole word. A bound on the sum of the weights excludes carries. -/

namespace FQHEResearch.ChargedB06

abbrev Row := List (ℕ × ℕ)

def total : Row → ℕ
  | [] => 0
  | (_,c) :: r => c + total r

def pack (v : ℕ → ℕ) : Row → ℕ
  | [] => 0
  | (j,c) :: r => c * v j + pack v r

def eval {K : Type*} [Semiring K] (x : ℕ → K) : Row → K
  | [] => 0
  | (j,c) :: r => (c : K) * x j + eval x r

theorem pack_eval {K : Type*} [Semiring K] (v : ℕ → ℕ) (r : Row) :
    (pack v r : K) = eval (fun j => (v j : K)) r := by
  induction r with
  | nil => simp [pack, eval]
  | cons a r ih =>
    obtain ⟨j,c⟩ := a
    simp [pack, eval, ih]

theorem digit_pack {v : ℕ → ℕ} {r : Row} {b : ℕ}
    (h : ∀ j i, digit (v j) i ≤ b) (hc : total r * b < base) (i : ℕ) :
    digit (pack v r) i = pack (fun j => digit (v j) i) r ∧
    digit (pack v r) i ≤ total r * b := by
  induction r generalizing i with
  | nil => simp [pack, total, digit]
  | cons a r ih =>
    obtain ⟨j,c⟩ := a
    rw [total, Nat.add_mul] at hc ⊢
    have hs (k : ℕ) := Nat.mul_le_mul_left c (h j k)
    have hm (k : ℕ) : c * digit (v j) k < base := by have := hs k; omega
    have ht (k : ℕ) := ih (by omega) k
    have ha (k : ℕ) : digit (c * v j) k + digit (pack v r) k ≤ c*b + total r*b := by
      rw [digit_scale hm]
      exact Nat.add_le_add (hs k) (ht k).2
    rw [pack, digit_add (fun k => (ha k).trans_lt hc)]
    refine ⟨?_, ha i⟩
    rw [pack, digit_scale hm, (ht i).1]

theorem digit_row {r : Row} (h : total r < base) (i : ℕ) :
    digit (pack unitWord r) i = pack (fun j => if j=i then 1 else 0) r := by
  have h1 (j k : ℕ) : digit (unitWord j) k ≤ 1 := by
    rw [digit_unit]; split <;> decide
  simpa only [digit_unit] using (digit_pack h1 (by simpa using h : total r * 1 < base) i).1

/-- Each packed entry has a 16-bit index followed by an 8-bit multiplier. -/
def decode : ℕ → ℕ → Row
  | 0, _ => []
  | n+1, v => (v % 65536, (v >>> 16) % 256) :: decode n (v >>> 24)

end FQHEResearch.ChargedB06
