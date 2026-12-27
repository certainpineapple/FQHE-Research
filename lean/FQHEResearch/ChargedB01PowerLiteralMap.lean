import FQHEResearch.ChargedB01PowerOriginalInjection
import FQHEResearch.ChargedB01PowerRowEquiv
import FQHEResearch.ChargedB01LiteralDomain

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerLiteralE (p m q : ℕ) :=
  chargedOriginalRowSpace m ((p*q:ℕ):ℂ)

noncomputable def chargedPowerLiteralRowEquiv (p m q : ℕ) (hp : 1≤p) (hm : m+4≤q+1) :
    (Fin 2 × Fin (m+2)→ℂ)≃ₗ[ℂ]chargedPowerLiteralE p m q :=
  LinearEquiv.ofBijective
    (chargedPowerRowCoordinates m ((p*q:ℕ):ℂ) (chargedPowerKappa p (m+2) (q+1))
      (chargedPowerC p) (by rfl))
    (chargedPowerRowCoordinates_bijective m _ _ _ (by rfl)
      (chargedPowerKappa_nonzero p (m+2) (q+1) hp (by omega)))

noncomputable def chargedPowerProjectionLinear {a q : ℕ} (p : ℕ) (κ c : ℂ) :
    ((Fin (q+1)→Fin 2 × Fin a)→ℂ)→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ where
  toFun T := chargedPowerProjection κ c T (chargedVandermonde^p)
  map_add' T U := by
    unfold chargedPowerProjection chargedQPProjectOnList
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' z T := by
    unfold chargedPowerProjection chargedQPProjectOnList
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Algebra.smul_def,
      MvPolynomial.algebraMap_eq,Finset.mul_sum,map_mul]
    apply Finset.sum_congr rfl
    intro u hu
    ring

/-- Exact Eq B.3 exterior-coordinate map, with physical row space
transported via the explicit reversible p-dependent coordinates. -/
noncomputable def chargedPowerLiteralProjection (p m q : ℕ) :
    chargedLiteralExterior m (q+1)→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ :=
  ((chargedPowerProjectionLinear (a:=m+2) (q:=q) p
      (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p)).comp
      (chargedAlternatingTensorSpace (m+2) (q+1)).subtype).comp
        (chargedLiteralExteriorTensorEquiv m (q+1)).toLinearMap

/-- Literal new B.4, not the old p=2 map. No even-N condition. -/
theorem chargedPowerLiteralProjection_injective (p m q : ℕ) (hp : 1≤p) (hm : m+4≤q+1) :
    Function.Injective (chargedPowerLiteralProjection p m q) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  let T := chargedLiteralExteriorTensorEquiv m (q+1) v
  have hz : chargedPowerProjection (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p)
      T.val ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^p)=0 := hv
  have hT := chargedB01_power_injective p (m+2) q hp (by omega)
    (chargedPowerKappa p (m+2) (q+1)) (chargedPowerKappa_nonzero p (m+2) (q+1) hp (by omega))
    T.val T.property hz
  apply (chargedLiteralExteriorTensorEquiv m (q+1)).injective
  rw [map_zero]
  exact Subtype.ext hT

theorem chargedPowerLiteralProjection_finrank (p m q : ℕ) (hp : 1≤p) (hm : m+4≤q+1) :
    Module.finrank ℂ (LinearMap.range (chargedPowerLiteralProjection p m q))=
      Nat.choose (2*m+4) (q+1) := by
  rw [←(LinearEquiv.ofInjective _ (chargedPowerLiteralProjection_injective p m q hp hm)).finrank_eq,
    chargedLiteralExterior_finrank]
  congr 1 <;> omega

end FQHEResearch
