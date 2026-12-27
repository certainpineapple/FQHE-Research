import FQHEResearch.JainA05RankStabilityMix
import FQHEResearch.JainA05RowSweep

/-! Paper I, §11. Slater expansion of a polynomial-row determinant
in B01's ordered row projection. -/

open Matrix Equiv Equiv.Perm
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant JainA02RelativeIdeal

variable {a p q : ℕ}

theorem localDet_mixture (p : ℕ) (v : Matrix (Fin (q+1)) (Fin 2 × Fin a) ℂ)
    (R : Fin 2 × Fin a → Row) :
    localDet p (fun i => ∑ b, v i b • R b) =
      ∑ r, chargedWedgeTensor v r •
        sweepRows (chargedVandermonde^p) (fun i => R (r i)) := by
  let F := sweepRows ((chargedVandermonde : P q)^p)
  have he (σ : Equiv.Perm (Fin (q+1))) :
      F (fun i => ∑ b, v (σ i) b • R b) =
        ∑ r : Fin (q+1) → Fin 2 × Fin a, (∏ i, v (σ i) (r i)) • F (fun i => R (r i)) := by
    rw [F.map_sum (α := fun _ => Fin 2 × Fin a) (fun i b => v (σ i) b • R b)]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact F.map_smul_univ (fun i => v (σ i) (r i)) (fun i => R (r i))
  change ∑ σ : Equiv.Perm (Fin (q+1)), ((sign σ : ℤ) : ℂ) •
    F (fun i => ∑ b, v (σ i) b • R b) = _
  simp only [he, Finset.smul_sum, smul_smul, chargedWedgeTensor, Matrix.det_apply,
    Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem sweep_power (κ c : ℂ) (r : Fin (q+1) → Fin 2 × Fin a)
    (H : P q) (l : List (Fin (q+1))) :
    sweep (fun i => localRow (powerBasis κ c (r i)) i) l H =
      chargedQPSecondRowsApply (chargedPowerBasisA κ c) chargedPowerBasisB (fun _ => 0) r l H := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sweep, chargedQPSecondRowsApply, ih, chargedSecondRowAt_zero_C]
    rfl

theorem localDet_power (p : ℕ) (κ c : ℂ) (v : Matrix (Fin (q+1)) (Fin 2 × Fin a) ℂ) :
    localDet p (fun i => ∑ b, v i b • powerBasis κ c b) =
      chargedPowerProjection κ c (chargedWedgeTensor v) (chargedVandermonde^p) := by
  rw [localDet_mixture]
  simp only [chargedPowerProjection, chargedQPProjectOnList, sweepRows_apply, sweep_power,
    Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- The actual polynomial-row determinant of a cleared wedge is
the B01 literal projection of its alternating coordinate tensor. -/
theorem localDet_cleared (L : ℕ) (ha : 2 ≤ a) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (T : Wedge a (q+1)) :
    localDet p (fun i => clearedPair p q L (pick T i)) =
      chargedPowerLiteralProjection p (a-2) q (encode (rowCoords L ha hp hm) T) := by
  let v := Matrix.of fun i => rowCoords L ha hp hm (pick T i)
  let κ := chargedPowerKappa p (a-2+2) (q+1)
  have he : (fun i => clearedPair p q L (pick T i)) =
      (fun i => ∑ b, v i b • powerBasis κ (chargedPowerC p) b) :=
    funext fun i => clearedPair_expansion L ha hp hm _
  rw [he, localDet_power]
  simp only [chargedPowerLiteralProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chargedLiteralExteriorTensorEquiv, encode, LinearEquiv.symm_apply_apply]
  rfl

end FQHEResearch.JainA05RankStability.Exterior
