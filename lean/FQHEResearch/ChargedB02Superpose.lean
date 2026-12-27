import FQHEResearch.ChargedB02GridRecovery

namespace FQHEResearch
open scoped BigOperators

/-- Electronic polynomial from CF configuration amplitudes in the
fixed row order. The columns need not be orthogonal. -/
noncomputable def chargedB02Superpose {I : Type*} [Fintype I] {N : ℕ}
    (W : I→MvPolynomial (Fin N) ℂ) :
    (I→ℂ)→ₗ[ℂ]MvPolynomial (Fin N) ℂ where
  toFun f := ∑ i,MvPolynomial.C (f i)*W i
  map_add' f g := by
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,MvPolynomial.smul_eq_C_mul,
      Finset.mul_sum,map_mul,mul_assoc]

theorem chargedB02Superpose_scale {I : Type*} [Fintype I] {N : ℕ}
    (W V : I→MvPolynomial (Fin N) ℂ) (a : ℂ)
    (h : ∀ i,MvPolynomial.C a*W i=V i) (f : I→ℂ) :
    a • chargedB02Superpose W f = chargedB02Superpose V f := by
  change a • (∑ i,MvPolynomial.C (f i)*W i)=∑ i,MvPolynomial.C (f i)*V i
  rw [MvPolynomial.smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,h]

/-- Transport an explicit left inverse over the common sphere
normalization. The physical branch then has the dimension of its
entire input even when the full two-level map is not injective. -/
theorem chargedB02ScaledRecovery {b a N : ℕ}
    (L : (chargedB02HighIndex b a→ℂ)→ₗ[ℂ]MvPolynomial (Fin N) ℂ)
    (D : MvPolynomial (Fin N) ℂ→ₗ[ℂ](chargedB02HighIndex b a→ℂ)) (z : ℂ)
    (h : ∀ f,D (z • L f)=f) :
    Function.LeftInverse (z • D) L ∧
      Module.finrank ℂ (LinearMap.range L)=Nat.choose a b := by
  have hi : Function.LeftInverse (z • D) L := by
    intro f
    rw [LinearMap.smul_apply,←map_smul,h]
  refine ⟨hi,?_⟩
  rw [←(LinearEquiv.ofInjective _ hi.injective).finrank_eq,Module.finrank_pi_fintype]
  simp [chargedB02HighIndex,Finset.card_powersetCard]

end FQHEResearch
