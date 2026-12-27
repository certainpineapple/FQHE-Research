import FQHEResearch.ChargedB01OriginalInjection
import FQHEResearch.ChargedPhysicalLinearMap

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedB01Kappa (a s : ℕ) : ℂ :=
  (2*(s-1):ℕ) - (a:ℂ)/2

theorem chargedB01Kappa_nonzero (a s : ℕ) (ha : a+2≤s) :
    chargedB01Kappa a s≠0 := by
  have hs : 2≤s := by omega
  have hreal : (0:ℝ)<(2*(s-1):ℕ)-(a:ℝ)/2 := by
    have h1 : (a:ℝ)+2≤(s:ℝ) := by exact_mod_cast ha
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤s)]
    push_cast
    linarith
  intro hz
  apply hreal.ne'
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_zero,chargedB01Kappa] using hz

def chargedAlternatingTensorSpace (a s : ℕ) :
    Submodule ℂ ((Fin s→Fin 2 × Fin a)→ℂ) where
  carrier := {T | chargedTensorAlt T}
  zero_mem' := by intro u i j h; simp
  add_mem' := by
    intro T U hT hU u i j h
    change T (u ∘ Equiv.swap i j)+U (u ∘ Equiv.swap i j)=-(T u+U u)
    rw [hT u i j h,hU u i j h,neg_add]
  smul_mem' := by
    intro c T hT u i j h
    change c*T (u ∘ Equiv.swap i j)=-(c*T u)
    rw [hT u i j h,mul_neg]

noncomputable def chargedProjectedTensorLinear (a s : ℕ) (κ : ℂ) :
    ((Fin s→Fin 2 × Fin a)→ℂ)→ₗ[ℂ]MvPolynomial (Fin s) ℂ where
  toFun := chargedProjectedTensor κ
  map_add' T U := by
    classical
    simp only [chargedProjectedTensor,Pi.add_apply,mul_add,add_mul,
      map_add,Finset.sum_add_distrib]
  map_smul' c T := by
    classical
    simp only [chargedProjectedTensor,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro π hπ
    apply Finset.sum_congr rfl
    intro τ hτ
    apply Finset.sum_congr rfl
    intro u hu
    rw [MvPolynomial.smul_monomial]
    congr 1
    simp [smul_eq_mul]
    ring

noncomputable def chargedB01PhysicalMap (a s : ℕ) :
    chargedAlternatingTensorSpace a s→ₗ[ℂ]MvPolynomial (Fin s) ℂ :=
  (chargedProjectedTensorLinear a s (chargedB01Kappa a s)).comp
    (chargedAlternatingTensorSpace a s).subtype

theorem chargedB01PhysicalMap_injective (a s : ℕ) (ha : a+2≤s) :
    Function.Injective (chargedB01PhysicalMap a s) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro T hT
  have hz : chargedProjectedTensor (chargedB01Kappa a s) T.val=0 := hT
  rw [←chargedProjectedTensor_eq_projection_DeltaSq] at hz
  have he := chargedB01_physical_injective a s ha _ (chargedB01Kappa_nonzero a s ha)
    T.val T.property hz
  exact Subtype.ext he

end FQHEResearch
