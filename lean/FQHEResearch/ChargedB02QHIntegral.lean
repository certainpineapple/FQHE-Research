import FQHEResearch.ChargedB02PowerFlux
import FQHEResearch.ChargedB01PowerPhysicalFinal

namespace FQHEResearch
open scoped BigOperators

/-- Slater determinant of the specified occupied rows in the actual
two-level exterior coordinates used for the B.4 sphere integral. -/
noncomputable def chargedB02Wedge {m q : ℕ}
    (A : Matrix (Fin (q+1)) (Fin 2 × Fin (m+2)) ℂ) : chargedLiteralExterior m (q+1) :=
  (chargedLiteralExteriorTensorEquiv m (q+1)).symm
    ⟨chargedWedgeTensor A,chargedWedgeTensor_alt A⟩

/-- Restriction of the literal B.4 integral to a family of occupied
Slater determinants. No full-space injectivity assumption is used. -/
noncomputable def chargedB02IntegralMap {b c m q : ℕ} (p : ℕ)
    (A : chargedB02HighIndex b c→Matrix (Fin (q+1)) (Fin 2 × Fin (m+2)) ℂ) :
    (chargedB02HighIndex b c→ℂ)→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ :=
  chargedB02Superpose (fun S=>chargedPowerActualProjection p m q (chargedB02Wedge (A S)))

theorem chargedB02IntegralMap_eq {b c m q : ℕ} (p : ℕ)
    (A : chargedB02HighIndex b c→Matrix (Fin (q+1)) (Fin 2 × Fin (m+2)) ℂ)
    (f : chargedB02HighIndex b c→ℂ) :
    chargedB02IntegralMap p A f =
      chargedPowerActualProjection p m q (∑ S,f S • chargedB02Wedge (A S)) := by
  simp only [chargedB02IntegralMap,chargedB02Superpose,LinearMap.coe_mk,AddHom.coe_mk,
    ←chargedPowerActualLinear_eq,map_sum,map_smul,MvPolynomial.smul_eq_C_mul]

theorem chargedB02Wedge_scaled {m q : ℕ} (p : ℕ)
    (A : Matrix (Fin (q+1)) (Fin 2 × Fin (m+2)) ℂ) :
    MvPolynomial.C ((((p*q+m:ℕ):ℂ)+2)^(q+1))*
      chargedPowerActualProjection p m q (chargedB02Wedge A) =
      chargedPowerProjection (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p)
        (chargedWedgeTensor A) (chargedVandermonde^p) := by
  rw [chargedPowerActualProjection_scaled]
  unfold chargedPowerLiteralProjection chargedB02Wedge
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

noncomputable def chargedB02IntegralAll (p h : ℕ) :
    (chargedB02HighIndex (h+1) (h+3)→ℂ)→ₗ[ℂ]
      MvPolynomial (Fin (chargedB02RemainingCount 0 h+2)) ℂ :=
  chargedB02IntegralMap (m:=h) (q:=chargedB02RemainingCount 0 h+1) p
    (fun S=>chargedB02AllOccupantMatrix (h+1) (chargedB02HighTuple S))

noncomputable def chargedB02IntegralPlus (p r h : ℕ) :
    (chargedB02HighIndex h (r+h+3)→ℂ)→ₗ[ℂ]
      MvPolynomial (Fin (chargedB02RemainingCount r h+1)) ℂ :=
  chargedB02IntegralMap (m:=r+h) (q:=chargedB02RemainingCount r h) p
    (fun S=>chargedB02OccupantMatrix r h (chargedB02HighTuple S))

theorem chargedB02IntegralAll_scaled (p h : ℕ) (F : chargedB02HighIndex (h+1) (h+3)→ℂ) :
    let q := chargedB02RemainingCount 0 h+1
    ((((p*q+h:ℕ):ℂ)+2)^(q+1)) • chargedB02IntegralAll p h F =
      chargedB02PowerAll p (chargedPowerKappa p (h+2) (q+1)) h F := by
  dsimp only
  unfold chargedB02IntegralAll chargedB02IntegralMap chargedB02PowerAll
  apply chargedB02Superpose_scale
  intro S
  exact chargedB02Wedge_scaled p _

theorem chargedB02IntegralPlus_scaled (p r h : ℕ) (F : chargedB02HighIndex h (r+h+3)→ℂ) :
    let q := chargedB02RemainingCount r h
    ((((p*q+(r+h):ℕ):ℂ)+2)^(q+1)) • chargedB02IntegralPlus p r h F =
      chargedB02PowerPlus p (chargedPowerKappa p (r+h+2) (q+1)) r h F := by
  dsimp only
  unfold chargedB02IntegralPlus chargedB02IntegralMap chargedB02PowerPlus
  apply chargedB02Superpose_scale
  intro S
  exact chargedB02Wedge_scaled p _

end FQHEResearch
