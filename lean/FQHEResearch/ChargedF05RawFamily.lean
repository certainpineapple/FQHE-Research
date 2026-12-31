import FQHEResearch.ChargedF05Families

/-! Regular dependence of the numerator after repeated marking. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows

variable {n p : ℕ} {ι : Type*} {A : Subalgebra ℂ (ι → ℂ)}
variable {W N : ι → Uni}

theorem Family.deriv {F : ι → V (n+1)} (h : Family A F) (i : Fin (n+1)) :
    Family A (fun t => chargedPartial i (F t)) := by
  induction h with
  | const z => exact .const _
  | add _ _ h k => simp only [chargedPartial_add]; exact h.add k
  | scale ha _ h =>
    simp only [smul_eq_C_mul,chargedPartial_mul,chargedPartial_C,zero_mul,zero_add]
    simpa only [smul_eq_C_mul] using Family.scale ha h

theorem Family.liftRow (h : Family A W) (i : Fin (n+1)) :
    Family A (fun t => chargedLiftRow i (W t)) := by
  induction h with
  | const z => exact .const _
  | add _ _ h k =>
    simp only [chargedLiftRow,Polynomial.eval₂_add] at *
    exact h.add k
  | scale ha _ h =>
    simpa only [chargedLiftRow,Polynomial.smul_eq_C_mul,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,smul_eq_C_mul] using Family.scale ha h

theorem Family.Brows (p : ℕ) (hW : Family A W) (hN : Family A N)
    (l : List (Fin (n+1))) {F : ι → V (chargedDoubleDim (n+1))} (hf : Family A F) :
    Family A (fun t => chargedPowerResidueRows 1 (c p) (W t) (N t) 1 l (F t)) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    let a : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
    let b : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
    simp only [chargedPowerResidueRows,chargedPowerResidueLocalRow,Pi.one_apply,
      one_ne_zero,if_false,chargedPowerClearedMixed]
    exact ((hW.liftRow a).mul (((Family.const (-C (c p))).mul (ih.deriv a)).add
      (ih.deriv b))).add ((hN.liftRow a).mul ih)

theorem raw_formula (p : ℕ) (W N : Uni) (F : V (n+1)) :
    raw p W N F = rename (chargedDoubleDiag (n+1))
      (chargedPowerResidueRows 1 (c p) W N 1 (List.finRange (n+1))
        (chargedPowerResidueInput p F)) := by
  rw [raw,chargedPowerClearedResidueProjection,Finset.sum_eq_single 1]
  · simp [pureB]
  · intro ε _ hε
    have hz (l : List (Fin (n+1))) : chargedPowerResidueRows 1 (c p) W N ε l 0 = 0 := by
      have h := chargedPowerResidueRows_C_mul 1 (c p) 0 W N ε l 0
      simpa using h
    simp [pureB,hε,chargedPowerResidueInput,hz]
  · simp

theorem Family.projection (p : ℕ) (hW : Family A W) (hN : Family A N)
    {F : ι → V n} (hf : Family A F) : Family A (fun t => raw p (W t) (N t) (F t)) := by
  cases n with
  | zero => exact hf
  | succ n =>
    simp only [raw_formula]
    refine Family.lin (Family.Brows p hW hN _ ?_) (rename (chargedDoubleDiag (n+1))).toLinearMap
    unfold chargedPowerResidueInput
    exact (((Family.const _).mul hf).lin (rename _).toLinearMap).mul (.const _)

end FQHEResearch.OrbitalWindow.Mark
