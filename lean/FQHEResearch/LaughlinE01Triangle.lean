import FQHEResearch.LaughlinE01Order
import Mathlib.Tactic.Abel

/-! The two orientations of the exchange term have nonnegative diagonal. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin
variable {s : ℕ} {i j : Fin s}

def pairOp (w : Perm (Fin s)) (i j : Fin s) (f : P s) : P s :=
  if w i < w j then exchange i j f else f - exchange j i f

def pairDiag (w : Perm (Fin s)) (i j : Fin s) (q : Exp s) : ℕ :=
  if q j < q i ∨ (q j = q i ∧ w j < w i) then 1 else 0

theorem exchange_lower (w : Perm (Fin s)) (q : Exp s) (h : q j < q i)
    (V : Submodule ℂ (P s)) (hV : ∀ p, Earlier w q p → mono p ∈ V) :
    exchange i j (mono q) - mono q ∈ V := by
  have hij : i ≠ j := by rintro rfl; omega
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (show q i - q j ≠ 0 by omega)
  rw [exchange_mono q hij h.le, he, Finset.sum_range_succ', move_zero, add_sub_cancel_right]
  apply V.sum_mem
  intro t ht
  simp only [Finset.mem_range] at ht
  exact hV _ (earlier_move w q hij _ (by omega) (by omega) (.inl (by omega)))

theorem pair_lower (w : Perm (Fin s)) (q : Exp s) (h : i ≠ j)
    (V : Submodule ℂ (P s)) (hV : ∀ p, Earlier w q p → mono p ∈ V) :
    pairOp w i j (mono q) - (pairDiag w i j q : ℂ) • mono q ∈ V := by
  have hn : w i ≠ w j := w.injective.ne h
  rcases lt_trichotomy (q j) (q i) with hq|hq|hq
  · have he := exchange_lower w q hq V hV
    simp only [pairOp, pairDiag, hq, true_or, if_true, Nat.cast_one, one_smul]
    split
    · exact he
    · next hw =>
      have ht := hV _ (earlier_swap w q (lt_of_le_of_ne (not_lt.mp hw) hn.symm) hq)
      rw [exchange_compl h, rename_mono, show (swap i j).symm = swap i j from rfl]
      convert V.add_mem he ht using 1
      abel
  · have hi : exchange i j (mono q) = 0 := by
      rw [exchange_mono q h hq.le, hq, Nat.sub_self]; simp
    have hj : exchange j i (mono q) = 0 := by
      rw [exchange_mono q h.symm hq.ge, hq, Nat.sub_self]; simp
    rcases lt_or_gt_of_ne hn with hw|hw
    · simp [pairOp, pairDiag, hi, hq, hw, not_lt.mpr hw.le]
    · simp [pairOp, pairDiag, hj, hq, hw, not_lt.mpr hw.le]
  · have he := V.neg_mem (exchange_lower w q hq V hV)
    simp only [pairOp, pairDiag, hq.ne', not_lt.mpr hq.le, false_and, or_self, if_false,
      Nat.cast_zero, zero_smul, sub_zero]
    split
    · next hw =>
      have ht := hV _ (earlier_swap w q hw hq)
      rw [exchange_compl h.symm, rename_mono, show (swap j i).symm = swap j i from rfl]
      convert V.sub_mem he ht using 1
      abel
    · simpa only [neg_sub] using he

end FQHEResearch.Laughlin
