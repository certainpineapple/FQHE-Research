import FQHEResearch.StaticD02SliceTests
import FQHEResearch.StaticD02Polarization
import Mathlib.Tactic.LinearCombination

/-! Extend the physical constraints off the real slice and extract all four entries. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def CleanZero (p M : ℕ) (T : Table n m) : Prop :=
  ∀ (e : Pair n) (s : Sample n) (z : Fin n → ℂ), Chart s z →
    MvPolynomial.eval z (rest e) ≠ 0 → Vanish p (pairAt M e s T)

theorem diag_vanish {M : ℕ} (hM : 0 < M) (T : Table n m)
    (hT : T ∈ sector (p+1) n m) (hv : CleanZero (p+1) M T) (e : Pair n)
    (z y : Fin n → ℂ) (hz : MvPolynomial.eval z (rest e) ≠ 0) :
    diag (entry T e z y) (y e.val.1) = 0 ∧
      entry T e z y 0 1 = entry T e z y 1 0 := by
  have test (w : Fin n → ℂ) (hw : MvPolynomial.eval w (rest e) ≠ 0) :
      diag (entry T e w (fun i => star (w i))) (star (w e.val.1)) = 0 ∧
      entry T e w (fun i => star (w i)) 0 1 = entry T e w (fun i => star (w i)) 1 0 := by
    obtain ⟨s,hs⟩ := chart_exists w
    exact slice_tests T hT e hM hs (hv e s w hs hw)
  constructor
  · apply (mul_eq_zero.mp (show MvPolynomial.eval z (rest e) *
        diag (entry T e z y) (y e.val.1) = 0 from ?_)).resolve_left hz
    refine independent (fun w v => MvPolynomial.eval w (rest e) *
      diag (entry T e w v) (v e.val.1)) ?_ ?_ z y
    · intro Z Y
      let A := entryPoly T e Z Y
      exact ⟨substitute Z (rest e) * (A 0 0 + (A 0 1 + A 1 0) * Y e.val.1 +
        A 1 1 * (Y e.val.1)^2), by intro t; simp [A, diag, eval_substitute, eval_entryPoly]⟩
    · intro w
      by_cases hw : MvPolynomial.eval w (rest e) = 0
      · exact mul_eq_zero_of_left hw _
      · exact mul_eq_zero_of_right _ (test w hw).1
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show MvPolynomial.eval z (rest e) *
        (entry T e z y 0 1 - entry T e z y 1 0) = 0 from ?_)).resolve_left hz
    refine independent (fun w v => MvPolynomial.eval w (rest e) *
      (entry T e w v 0 1 - entry T e w v 1 0)) ?_ ?_ z y
    · intro Z Y
      exact ⟨substitute Z (rest e) * (entryPoly T e Z Y 0 1 - entryPoly T e Z Y 1 0),
        by intro t; simp [eval_substitute, eval_entryPoly]⟩
    · intro w
      by_cases hw : MvPolynomial.eval w (rest e) = 0
      · exact mul_eq_zero_of_left hw _
      · exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (test w hw).2)

theorem entries_vanish {M : ℕ} (hM : 0 < M) (T : Table n m)
    (hT : T ∈ sector (p+1) n m) (hv : CleanZero (p+1) M T) (e : Pair n)
    (z y : Fin n → ℂ) (hz : MvPolynomial.eval z (rest e) ≠ 0) (a b : Fin 2) :
    entry T e z y a b = 0 := by
  have he (k : ℂ) : diag (entry T e z y) k = 0 := by
    let y' := Function.update y e.val.1 k
    have h := (diag_vanish hM T hT hv e z y' hz).1
    have hy : entry T e z y' = entry T e z y := by
      funext r t
      apply entry_spectators
      intro i hi
      exact Function.update_of_ne (spectator_ne hi).1 _ _
    rw [hy, show y' e.val.1 = k by simp [y']] at h
    exact h
  have hs := (diag_vanish hM T hT hv e z y hz).2
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he (-1)
  unfold diag at h₀ h₁ h₂
  fin_cases a <;> fin_cases b
  · change entry T e z y 0 0 = 0
    linear_combination h₀
  · change entry T e z y 0 1 = 0
    linear_combination h₁ / 4 - h₂ / 4 + hs / 2
  · change entry T e z y 1 0 = 0
    linear_combination h₁ / 4 - h₂ / 4 - hs / 2
  · change entry T e z y 1 1 = 0
    linear_combination h₁ / 2 + h₂ / 2 - h₀

end
end FQHEResearch.StaticD02
