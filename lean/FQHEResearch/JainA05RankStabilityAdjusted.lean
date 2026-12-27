import FQHEResearch.JainA05RankStabilityFamily

/-! Paper I, §11. Moving the d copies of the exterior monomial
from the input to the cleared output before using B01. -/

open Polynomial Equiv
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA05RowSpan
open JainA05RowPermutation JainA02RelativeIdeal

variable {N q r d L : ℕ}

noncomputable def sweepLinear (R : Fin (N+1) → Row) : P N →ₗ[ℂ] P N where
  toFun H := sweepRows H R
  map_add' _ _ := sweep_add _ _ _ _
  map_smul' _ _ := sweep_smul _ _ _ _

noncomputable def determinant (R : Fin (N+1) → Row) : P N →ₗ[ℂ] P N :=
  ∑ σ : Perm (Fin (N+1)), parity σ • sweepLinear (R ∘ σ)

theorem determinant_apply (R : Fin (N+1) → Row) (H : P N) :
    determinant R H = detOn R H := by
  rw [detOn_sum,determinant,LinearMap.sum_apply]
  rfl

noncomputable def mixed (e : Split N q r) (L d : ℕ) (R : Fin (N+1) → Row) (i : Fin (N+1)) :=
  Sum.elim (fun _ => adjusted L d (R i)) (fun _ => R i) (e i)

noncomputable def mixedDet (e : Split N q r) (L d : ℕ) (R : Fin (N+1) → Row) :
    P N →ₗ[ℂ] P N :=
  ∑ σ : Perm (Fin (N+1)), parity σ • sweepLinear (mixed e L d (R ∘ σ))

noncomputable def sidePower (e : Split N q r) (j : ℕ) (i : Fin (N+1)) : ℂ[X] :=
  Sum.elim (fun _ => X^j) (fun _ => 1) (e i)

theorem sidePower_prod (e : Split N q r) (j : ℕ) :
    (∏ i, chargedLiftRow i (sidePower e j i)) = MvPolynomial.rename (outIdx e) (W q ^ j) := by
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, W, map_pow, map_prod,
    ← Finset.prod_pow]
  simp [sidePower, chargedLiftRow, outIdx]

theorem sweep_mixed (e : Split N q r) (h : d < L) (R : Fin (N+1) → Row) (H : P N) :
    sweepRows (MvPolynomial.rename (outIdx e) (W q ^ d) * H) (mixed e L d R) =
      MvPolynomial.rename (outIdx e) (W q ^ L) * sweepRows H R := by
  rw [← sidePower_prod, ← sidePower_prod, ← sweep_right_family, ← sweep_left_family]
  apply congrArg (sweepRows H)
  funext i
  obtain ⟨b,rfl⟩ := e.symm.surjective i
  cases b with
  | inl j =>
    simp only [sidePower, mixed, Equiv.apply_symm_apply, Sum.elim_inl]
    exact right_adjusted h _
  | inr i =>
    simp [sidePower,mixed,JainA05RowProducts.rightMul,JainA05RowProducts.leftMul]

theorem mixedDet_clears (e : Split N q r) (h : d < L) (R : Fin (N+1) → Row) (H : P N) :
    mixedDet e L d R (MvPolynomial.rename (outIdx e) (W q ^ d) * H) =
      MvPolynomial.rename (outIdx e) (W q ^ L) * determinant R H := by
  rw [determinant_apply, detOn_sum, Finset.mul_sum, mixedDet, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply, mul_smul_comm]
  exact congrArg (parity σ • ·) (sweep_mixed e h _ _)

end FQHEResearch.JainA05RankStability.Exterior
