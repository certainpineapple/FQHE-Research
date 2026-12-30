import FQHEResearch.ChargedF03Minor

/-! Lowest-branch projection with arbitrary particle number.
No need to write the flux as an increment above an even closed shell. -/

namespace FQHEResearch.ManyHoles
open scoped BigOperators

variable {m q b : ℕ}

theorem read_wedge (e : Fin (q+1) ≃ Fin (m+1) ⊕ Fin b)
    (f : chargedB02HighIndex b (m+3) → ℂ) (T : chargedB02HighIndex b (m+3)) :
    read e T (chargedLiteralExteriorTensorEquiv m (q+1)
        (∑ S, f S • chargedB02Wedge (rows e S))).val = f T := by
  classical
  let V := (chargedAlternatingTensorSpace (m+2) (q+1)).subtype
  change read e T (V (chargedLiteralExteriorTensorEquiv m (q+1) _)) = _
  simp only [chargedB02Wedge,map_sum,map_smul,LinearEquiv.apply_symm_apply]
  change (∑ S, f S • read e T (chargedWedgeTensor (rows e S))) = _
  simp [read_rows]

noncomputable def lowest (p : ℕ) (e : Fin (q+1) ≃ Fin (m+1) ⊕ Fin b) :
    (chargedB02HighIndex b (m+3) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (q+1)) ℂ :=
  chargedB02IntegralMap (m:=m) (q:=q) p (rows e)

theorem lowest_injective (p : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (e : Fin (q+1) ≃ Fin (m+1) ⊕ Fin b) :
    Function.Injective (lowest p e) := by
  intro f g h
  unfold lowest at h
  rw [chargedB02IntegralMap_eq,chargedB02IntegralMap_eq] at h
  have hfg := chargedPowerActualProjection_injective p m q hp hm h
  funext T
  rw [←read_wedge e f T,hfg,read_wedge]

theorem lowest_le (p : ℕ) (e : Fin (q+1) ≃ Fin (m+1) ⊕ Fin b) :
    LinearMap.range (lowest p e) ≤ LinearMap.range (chargedPowerActualLinear p m q) := by
  rintro _ ⟨f,rfl⟩
  refine ⟨∑ S, f S • chargedB02Wedge (rows e S),?_⟩
  rw [chargedPowerActualLinear_eq,lowest,chargedB02IntegralMap_eq]

theorem lowest_finrank (p : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (e : Fin (q+1) ≃ Fin (m+1) ⊕ Fin b) :
    Module.finrank ℂ (LinearMap.range (lowest p e)) = (m+3).choose b := by
  rw [←(LinearEquiv.ofInjective _ (lowest_injective p hp hm e)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [chargedB02HighIndex,Finset.card_powersetCard]

end FQHEResearch.ManyHoles
