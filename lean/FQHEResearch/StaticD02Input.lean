import FQHEResearch.StaticD02Rows
import FQHEResearch.StaticD02Fubini

/-! Pointwise identification with the homogeneous B01 input before integration. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open JainSphereChart MeasureTheory

theorem low_apply {M : ℕ} (r : Fin n → Fin (M+1)) (s : Sample n) :
    lowMode M r s =
    ∏ i, hol (M - (r i).val) (r i).val (radius s i) (phase s i) := by
  rw [lowMode, ContinuousMap.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.pow_apply]
  exact (chart_hol (s i) _ _).symm

theorem delta_apply (s : Sample (q+1)) :
    delta (q := q) u v s = chargedB01SphereVandermonde q (radius s) (phase s) := by
  rw [delta, ContinuousMap.sum_apply, chargedB01SphereVandermonde]
  apply Finset.sum_congr rfl
  intro π _
  rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.prod_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.pow_apply]
  exact (chart_hol (s i) _ _).symm

def basisChange (p m q : ℕ) :=
  transform (rowMatrix (chargedPowerPhysicalBasisF p m q) (chargedPowerPhysicalBasisG p m q))
    (q+1) ∘ₗ (chargedLiteralExteriorTensorEquiv m (q+1)).toLinearMap

def input (p m q : ℕ) (x : chargedLiteralExterior m (q+1)) :=
  chargedB01PowerSphereInput (q := q) p m (chargedPowerPhysicalBasisF p m q)
    (chargedPowerPhysicalBasisG p m q) (chargedLiteralExteriorTensorEquiv m (q+1) x).val

theorem parent_apply (p : ℕ) (x : chargedLiteralExterior m (q+1)) (s : Sample (q+1)) :
    wave _ _ (table _ _ _ (parent p m q (basisChange p m q x))) s =
      input p m q x (radius s) (phase s) := by
  rw [parent_wave, ContinuousMap.mul_apply, ContinuousMap.pow_apply, delta_apply,
    mul_comm, basisChange, comp_apply, transformed_wave]
  simp_rw [row_sum]
  rfl

theorem overlap_integral {M : ℕ} (x : States p n M) (r : Fin n → Fin (M+1)) :
    overlap p n M x r =
      ∫ s, star (lowMode M r s) * wave _ _ (table p n M x) s ∂sphere n := by
  obtain ⟨T,rfl⟩ := (coordinates p n M).surjective x
  simp only [table, comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change @inner ℂ _ _ (realization n (lowMode M r)) (realization n (wave n M T.val)) = _
  rw [sphere_inner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

end
end FQHEResearch.StaticD02
