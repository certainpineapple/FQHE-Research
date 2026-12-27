import FQHEResearch.ChargedB02PowerResidual
import FQHEResearch.ChargedB02Superpose

namespace FQHEResearch
open scoped BigOperators

/-- Differential form of the projected QH branch with n+1 singletons
and h pairs. There are n+h+1 filled low rows and h high rows. -/
noncomputable def chargedB02PowerPlus (p : ℕ) (κ : ℂ) (n h : ℕ) :
    (chargedB02HighIndex h (n+h+3)→ℂ)→ₗ[ℂ]
      MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ :=
  chargedB02Superpose fun S=>
    chargedPowerProjection κ (chargedPowerC p)
      (chargedWedgeTensor (chargedB02OccupantMatrix n h (chargedB02HighTuple S)))
      (chargedVandermonde^p)

noncomputable def chargedB02PowerPlusFactor (p : ℕ) (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ) : ℂ :=
  chargedB02PowerFactor p κ h ∅ z*
    (∏ j,chargedB02LeftWeight κ n h j)*
    (Matrix.vandermonde (chargedB02AllCenters n h z Z)).det*
    MvPolynomial.eval Z
      (chargedPowerWCross p (chargedCenterProduct (Finset.univ.image z))*
        ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p))

theorem chargedB02PowerPlusFactor_ne (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0) (n h : ℕ)
    (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ)
    (hz : Function.Injective z) (hZ : Function.Injective Z) (hcross : ∀ i j,z i≠Z j) :
    chargedB02PowerPlusFactor p κ n h z Z≠0 := by
  classical
  unfold chargedB02PowerPlusFactor
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero
    (chargedB02PowerFactor_ne p hp κ hκ h ∅ z hz (by simp)) ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr (fun j _=>chargedB02LeftWeight_nonzero κ hκ n h j)
  · exact chargedB02Vandermonde_numeric_nonzero _ (chargedB02AllCenters_injective n h z Z hz hZ hcross)
  · rw [map_mul,map_pow]
    apply mul_ne_zero _ (pow_ne_zero _ ((chargedB02Delta_eval_ne_zero_iff Z).mpr hZ))
    simp only [chargedPowerWCross,map_prod,map_pow,chargedB02Lift_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply pow_ne_zero
    rw [chargedCenterProduct_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact sub_ne_zero.mpr (Ne.symm (hcross j i))

theorem chargedB02PowerPlus_occupied (p : ℕ) (hp : 1≤p) (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (hz : Function.Injective z) (Z : Fin (n+1)→ℂ)
    (r : Fin h→Fin (n+h+3)) :
    MvPolynomial.eval Z (chargedB02PowerPairsPlus p n h z
      (chargedPowerProjection κ (chargedPowerC p) (chargedWedgeTensor (chargedB02OccupantMatrix n h r))
        (chargedVandermonde^p))) =
      chargedB02PowerPlusFactor p κ n h z Z*
        MvPolynomial.eval z (chargedB02HighPoly r) := by
  classical
  let T := chargedWedgeTensor (chargedB02OccupantMatrix n h r)
  have hAlt : chargedTensorAlt T := chargedWedgeTensor_alt _
  have hUalt := chargedB02PairChain_alt n h z T hAlt
  have hB := chargedB02Occupant_BKernel n h z r
  have he := chargedB02PowerPairs_plus p hp κ n h ∅ z hz (by simp) T hAlt
  rw [chargedB02Power_empty,one_mul,Finset.empty_union] at he
  change MvPolynomial.eval Z (chargedB02PowerPairsPlus p n h z
    (chargedPowerProjection κ (chargedPowerC p) T (chargedVandermonde^p)))=_
  rw [he,map_mul,MvPolynomial.eval_C,chargedB02PowerResidual_eval κ _ Z _ hUalt hB,
    chargedB02PairChain_covector_eval n h z _ T hAlt,chargedB02Occupant_covector_det,
    chargedB02PowerPlusFactor,chargedB02HighPoly_eval]
  have he' : chargedB02HighNumeric z r=Matrix.of (fun i j : Fin h=>z j^(r i).val) := by
    ext i j; rfl
  rw [he']
  ring

theorem chargedB02PowerPlus_readout (p : ℕ) (hp : 1≤p) (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (hz : Function.Injective z) (Z : Fin (n+1)→ℂ)
    (F : chargedB02HighIndex h (n+h+3)→ℂ) :
    MvPolynomial.eval Z (chargedB02PowerPairsPlus p n h z (chargedB02PowerPlus p κ n h F)) =
      chargedB02PowerPlusFactor p κ n h z Z*MvPolynomial.eval z (chargedB02HighCombination F) := by
  classical
  simp only [chargedB02PowerPlus,chargedB02Superpose,LinearMap.coe_mk,AddHom.coe_mk,
    chargedB02HighCombination,map_sum,←MvPolynomial.smul_eq_C_mul,map_smul,
    MvPolynomial.smul_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [chargedB02PowerPlus_occupied p hp κ n h z hz Z]
  ring

noncomputable def chargedB02PowerPlusDecoder (p : ℕ) (κ : ℂ) (n h : ℕ) :
    MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ→ₗ[ℂ]
      (chargedB02HighIndex h (n+h+3)→ℂ) :=
  let Z := chargedB02Extra (n+h+3) (n+1)
  chargedB02GridRecover (n+h+3)
    (fun z=>(chargedB02Eval Z).comp (chargedB02PowerPairsPlus p n h z))
    (fun z=>chargedB02PowerPlusFactor p κ n h z Z)

theorem chargedB02PowerPlusDecoder_apply (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0) (n h : ℕ)
    (F : chargedB02HighIndex h (n+h+3)→ℂ) :
    chargedB02PowerPlusDecoder p κ n h (chargedB02PowerPlus p κ n h F)=F := by
  unfold chargedB02PowerPlusDecoder
  dsimp only
  apply chargedB02GridRecover_eq
  intro t ht
  have hz := (chargedB02Nodes_injective (n+h+3)).comp ht
  exact ⟨chargedB02PowerPlusFactor_ne p hp κ hκ n h _ _ hz
    (chargedB02Extra_injective _ _) (fun i j=>chargedB02Nodes_ne_extra _ _ (t i) j),
    chargedB02PowerPlus_readout p hp κ n h _ hz _ F⟩

end FQHEResearch
