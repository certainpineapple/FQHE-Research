import FQHEResearch.ChargedB02PowerTerminal
import FQHEResearch.ChargedB02PowerSingles

namespace FQHEResearch
open scoped BigOperators

/-- All-paired QH case. The physical shell half-size is h+1. -/
noncomputable def chargedB02PowerAll (p : ℕ) (κ : ℂ) (h : ℕ) :
    (chargedB02HighIndex (h+1) (h+3)→ℂ)→ₗ[ℂ]
      MvPolynomial (Fin (chargedB02RemainingCount 0 h+2)) ℂ :=
  chargedB02Superpose fun S=>
    chargedPowerProjection κ (chargedPowerC p)
      (chargedWedgeTensor (chargedB02AllOccupantMatrix (h+1) (chargedB02HighTuple S)))
      (chargedVandermonde^p)

theorem chargedB02PowerAll_occupied (p : ℕ) (hp : 1≤p) (κ : ℂ) (h : ℕ)
    (z : Fin (h+1)→ℂ) (hz : Function.Injective z) (r : Fin (h+1)→Fin (h+3)) :
    chargedB02PowerPairs p 0 (h+1) z
      (chargedPowerProjection κ (chargedPowerC p)
        (chargedWedgeTensor (chargedB02AllOccupantMatrix (h+1) r))
        (chargedVandermonde^p)) =
      MvPolynomial.C (chargedB02PowerFactor p κ (h+1) ∅ z*(Matrix.vandermonde z).det*
        MvPolynomial.eval z (chargedB02HighPoly r)) := by
  have he := chargedB02PowerPairs_all p hp κ h ∅ z hz (by simp) _
    (chargedWedgeTensor_alt (chargedB02AllOccupantMatrix (h+1) r))
  rw [chargedB02Power_empty,one_mul,chargedB02AllOccupant_det] at he
  rw [chargedB02HighPoly_eval,mul_assoc]
  exact he

theorem chargedB02PowerAll_readout (p : ℕ) (hp : 1≤p) (κ : ℂ) (h : ℕ)
    (z : Fin (h+1)→ℂ) (hz : Function.Injective z)
    (F : chargedB02HighIndex (h+1) (h+3)→ℂ) :
    MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
      (chargedB02PowerPairs p 0 (h+1) z (chargedB02PowerAll p κ h F)) =
      chargedB02PowerFactor p κ (h+1) ∅ z*(Matrix.vandermonde z).det*
        MvPolynomial.eval z (chargedB02HighCombination F) := by
  classical
  simp only [chargedB02PowerAll,chargedB02Superpose,LinearMap.coe_mk,AddHom.coe_mk,
    chargedB02HighCombination,map_sum,←MvPolynomial.smul_eq_C_mul,map_smul,
    MvPolynomial.smul_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [chargedB02PowerAll_occupied p hp κ h z hz,MvPolynomial.eval_C]
  ring

noncomputable def chargedB02PowerAllDecoder (p : ℕ) (κ : ℂ) (h : ℕ) :
    MvPolynomial (Fin (chargedB02RemainingCount 0 h+2)) ℂ→ₗ[ℂ]
      (chargedB02HighIndex (h+1) (h+3)→ℂ) :=
  chargedB02GridRecover (h+3)
    (fun z=>(chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp (chargedB02PowerPairs p 0 (h+1) z))
    (fun z=>chargedB02PowerFactor p κ (h+1) ∅ z*(Matrix.vandermonde z).det)

theorem chargedB02PowerAllDecoder_apply (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0) (h : ℕ)
    (F : chargedB02HighIndex (h+1) (h+3)→ℂ) :
    chargedB02PowerAllDecoder p κ h (chargedB02PowerAll p κ h F)=F := by
  unfold chargedB02PowerAllDecoder
  apply chargedB02GridRecover_eq
  intro t ht
  have hz := (chargedB02Nodes_injective (h+3)).comp ht
  exact ⟨mul_ne_zero (chargedB02PowerFactor_ne p hp κ hκ (h+1) ∅ _ hz (by simp))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hz),
    chargedB02PowerAll_readout p hp κ h _ hz F⟩

end FQHEResearch
