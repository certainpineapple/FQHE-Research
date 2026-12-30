import FQHEResearch.LaughlinE01Block
import Mathlib.Tactic.Linarith

/-! The support of the cubic Vandermonde lies at the prescribed flux
and the two offsets agree after reversal. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin MvPolynomial

variable {s a b N : ℕ}

theorem root_balance (hs : s+1 = a+b) :
    (root 3 a : ℤ) + b * (3*(s : ℤ)) = root 3 b + (root 3 (s+1) : ℤ) := by
  have h (n : ℕ) : 2 * (root 3 n : ℤ) = 3 * n * ((n : ℤ)-1) := by
    cases n with
    | zero => simp [root]
    | succ n =>
      have ht := congrArg (Nat.cast : ℕ → ℤ) (double_choose (n+1))
      rw [Nat.add_sub_cancel] at ht
      push_cast at ht
      rw [root]
      push_cast
      linarith
  have ht : (s : ℤ)+1 = a+b := by omega
  have h' := h (s+1)
  push_cast at h'
  rw [ht] at h'
  have ht' : (s : ℤ) = a+b-1 := by omega
  rw [ht']
  nlinarith [h a, h b]

theorem support_info {q : Exp (s+1)}
    (h : coeff (idx q) (Δ (s+1) ^ 3) ≠ 0) :
    (∀ i, q i ≤ 3*s) ∧ size q = root 3 (s+1) := by
  constructor
  · rw [delta_coeff] at h
    obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split at hσ
    · next he =>
      subst q
      intro i
      have ht := reflected_exp σ i
      rw [Nat.add_sub_cancel] at ht
      omega
    · contradiction
  · have hd := (delta_grade (s+1)).pow 3
    rw [← size_degree, Finsupp.degree_eq_weight_one, root, mul_comm 3]
    exact congrArg (Nat.cast : ℕ → ℤ) (hd h)

theorem size_join (e : Layout N a b) (x : Exp a) (y : Exp b) :
    size (join e x y) = size x + size y := by
  rw [size, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  simp [join, size]

theorem offset_eq (hs : s+1 = a+b) (e : Layout (s+1) a b) (q : Exp (s+1))
    (h : coeff (idx q) (Δ (s+1) ^ 3) ≠ 0) :
    size (Laughlin.flip (3*s) (south e q)) - root 3 b = size (north e q) - root 3 a := by
  obtain ⟨hb,hd⟩ := support_info h
  have hw : size (north e q) + size (south e q) = root 3 (s+1) := by
    rw [← size_join e, join_parts, hd]
  have he : size (Laughlin.flip (3*s) (south e q)) + size (south e q) = b * (3*(s : ℤ)) := by
    have hp (i : Fin b) :
        (Laughlin.flip (3*s) (south e q) i : ℤ) + south e q i = 3*(s : ℤ) := by
      have ht : south e q i ≤ 3*s := hb _
      rw [Laughlin.flip, Nat.cast_sub ht]; push_cast; omega
    rw [size, size, ← Finset.sum_add_distrib]
    simp [hp]
  linarith [root_balance hs]

end FQHEResearch.LaughlinE03