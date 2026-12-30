import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Basic

/-! The sorted tuples of B.29. The natural number labelling a tuple
is its occupation word ∑ 16^aᵢ, with one hexadecimal digit per orbital.
All particle numbers used below are less than sixteen. -/

namespace FQHEResearch.ChargedB06

def lower : ℕ → ℕ
  | 3 => 2
  | 4 => 6
  | 5 => 11
  | 6 => 18
  | 7 => 26
  | 8 => 36
  | _ => 0

def orb (x : ℕ) : ℕ := 1 <<< (4*x)

def choices {α : Type} (join : α → α → α) (empty : α) (g : ℕ → α) : ℕ → α
  | 0 => empty
  | k+1 => join (g k) (choices join empty g k)

/-- At position k choose the next exponent between lo and the remaining
average. Enforce the prefix bound, allowing one lost power for a row of
the common derivative. The remaining n entries are at most f apiece. -/
def partitions {α : Type} (join : α → α → α) (empty : α) (g : ℕ → α)
    (f D loss : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → α
  | 0, _, _, d, a => if d == 0 then g a else empty
  | n+1, k, lo, d, a =>
    let start := max lo (max (d-n*f) (lower k - loss - (D-d)))
    choices join empty (fun j =>
      let x := start+j
      partitions join empty g f D loss n (k+1) x (d-x) (a + orb x))
      (min f (d/(n+1)) + 1 - start)

def labels (N f D loss : ℕ) : Set ℕ :=
  partitions (· ∪ ·) ∅ (fun k => {k}) f D loss N 1 0 D 0

def mask (N f D loss : ℕ) (g : ℕ → ℕ) : ℕ :=
  partitions (· ||| ·) 0 g f D loss N 1 0 D 0

private theorem bit_choices (i : ℕ) (g : ℕ → ℕ) (u : ℕ → ℕ) (s : ℕ → Set ℕ)
    (h : ∀ j, (u j).testBit i = true ↔ ∃ k ∈ s j, (g k).testBit i = true) (n : ℕ) :
    (choices (· ||| ·) 0 u n).testBit i = true ↔
      ∃ k ∈ choices (· ∪ ·) ∅ s n, (g k).testBit i = true := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    simp only [choices, Nat.testBit_or, Bool.or_eq_true, h, ih, Set.mem_union,
      or_and_right, exists_or]

theorem bit_mask (N f D loss i : ℕ) (g : ℕ → ℕ) :
    (mask N f D loss g).testBit i = true ↔ ∃ k ∈ labels N f D loss, (g k).testBit i = true := by
  unfold mask labels
  -- The bound D remains fixed in the recursive argument.
  suffices ∀ (n k lo e a : ℕ),
      (partitions (· ||| ·) 0 g f D loss n k lo e a).testBit i = true ↔
      ∃ b ∈ partitions (· ∪ ·) ∅ (fun j => ({j} : Set ℕ)) f D loss n k lo e a,
        (g b).testBit i = true from this _ _ _ _ _
  intro n
  induction n with
  | zero => intro k lo e a; simp only [partitions]; split <;> simp
  | succ n ih =>
    intro k lo e a
    rw [partitions, partitions]
    apply bit_choices
    exact fun j => ih _ _ _ _

end FQHEResearch.ChargedB06
