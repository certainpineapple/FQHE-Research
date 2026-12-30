import FQHEResearch.JainA07Annihilation
import FQHEResearch.JainA06Threshold

/-! Eq. (84) in the full labelled monomial basis of Eq. (108).
Counting all labelled configurations incorporates multiplicities
for both exchange characters. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02FluxBasis JainA02PhysicalAdjoint JainA02PhysicalHilbert
open JainA02FluxHilbert JainA01PhysicalRiesz JainA06

variable {k p M : ℕ} (q : Direction k M)

theorem Z_weighted :
    Z q = ∑ a, conj (coeffVector (polynomial q.v) a) *
      configWeight k M a * coeffVector (polynomial q.v) a := by
  change Z q = weightedInner (polynomial q.v) (polynomial q.v)
  rw [← physical_inner,polynomial,LinearEquiv.apply_symm_apply]
  rfl

noncomputable def originRow (a : Config k M) : ℂ :=
  (differential q (vectorPoly (Pi.single a 1)).val).coeff 0

theorem originRow_eq (a : Config k M) :
    originRow q a = conj (coeffVector (polynomial q.v) a) * configWeight k M a := by
  let f : FluxSpace k M := vectorPoly (Pi.single a 1)
  have h := differential_zero q (physicalEquiv k M f)
  have he := physical_inner (polynomial q.v) f
  rw [show physicalEquiv _ _ (polynomial q.v) = q.v from
    (physicalEquiv k M).apply_symm_apply _] at he
  rw [show polynomial (physicalEquiv k M f) = f from (physicalEquiv k M).symm_apply_apply _,
    he,weightedInner] at h
  simp only [f,coeff_vectorPoly,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  exact h

theorem Z_rows :
    Z q = ∑ a, conj (originRow q a) * originRow q a / configWeight k M a := by
  rw [Z_weighted]
  apply Finset.sum_congr rfl
  intro a _
  have hw : conj (configWeight k M a) = configWeight k M a := configWeight_star a
  rw [originRow_eq,map_mul,hw,starRingEnd_self_apply]
  apply (eq_div_iff (configWeight_ne_zero a)).mpr
  ring

theorem Z_positive (hq : q.v ≠ 0) : 0 < (Z q).re := by
  rw [Z,inner_self_eq_norm_sq_to_K]
  change 0 < ((‖q.v‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr hq) _

theorem six_Z_positive (hp : 1 ≤ p) (hM : 5*p+1 ≤ M) :
    0 < (Z (sixDirection p M)).re :=
  Z_positive _ ((six_present_iff hp).mpr hM)

end FQHEResearch.JainA07