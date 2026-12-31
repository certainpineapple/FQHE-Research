import FQHEResearch.ChargedB09OrdinaryTransfer
import FQHEResearch.ChargedB09Flat

namespace FQHEResearch.ChargedB09
open MvPolynomial JainA02FluxBasis JainA08Occupation JainA08Orbit
open JainA02GlobalRaise JainA02OriginalSinglet

theorem physicalSlater_flux (W : Fin 8 → Operator) :
    Promotion.slater (q:=7) (m:=3) 2 W ∈ FluxSpace 7 17 := by
  unfold Promotion.slater
  apply Submodule.sum_mem
  intro e _
  have he (c : ℂ) :
      monomial (chargedExponentVector (fun i => (e i).val)) c =
      c • configMonomial e := by
    simp [configMonomial,configExponent,chargedExponentVector, MvPolynomial.smul_monomial]
  rw [he]
  exact Submodule.smul_mem _ _ (configMonomial_mem e)

theorem physicalSlater_statistics (W : Fin 8 → Operator) :
    Statistics 2 (Promotion.slater (q:=7) (m:=3) 2 W) := by
  apply (JainK01Alternant.statistics_coordinates 2 _).mpr
  rw [slater_K01_coordinates,JainK01Alternant.slater_alt (by decide : 1 ≤ 2)]
  exact JainK01Alternant.alt_symmetry _ _

theorem exteriorSynthesis_flux (k h : ℕ) (x : ExteriorHilbert k h) :
    exteriorSynthesis k h x ∈ FluxSpace 7 17 := by
  change (∑ S : ExteriorRows k h, (x S / sqrtGauge S) • exteriorSlater S) ∈ _
  apply Submodule.sum_mem
  intro S _
  exact Submodule.smul_mem _ _ (physicalSlater_flux (exteriorRowOp S))

theorem exteriorSynthesis_statistics (k h : ℕ) (x : ExteriorHilbert k h) :
    Statistics 2 (exteriorSynthesis k h x) := by
  apply (statistics_iff 2 _).mpr
  intro σ
  change rename σ (∑ S : ExteriorRows k h, (x S / sqrtGauge S) • exteriorSlater S) =
    character 2 σ • ∑ S : ExteriorRows k h, (x S / sqrtGauge S) • exteriorSlater S
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have hS : Statistics 2 (exteriorSlater S) := physicalSlater_statistics (exteriorRowOp S)
  rw [map_smul,(statistics_iff 2 _).mp hS σ,smul_comm]

theorem normalizeSparse_flat (k h L : ℕ) (hk : k≤14) (hL : L≤68)
    (x : ℕ → ℂ) (hs : Supported k h L x) (hh : Highest k x) :
    exteriorSynthesis k h (normalizeSparse k h x) ∈ Electronic.flat (68-L) := by
  apply Electronic.flat_iff.mpr
  obtain ⟨hr,he⟩ := normalizeSparse_physical_HW k h L hk x hs hh
  refine ⟨exteriorSynthesis_flux _ _ _,exteriorSynthesis_statistics _ _ _,hr,?_⟩
  have he' : ((68-L : ℤ):ℂ) = ((68-L : ℕ):ℂ) := by
    rw [Nat.cast_sub hL]
    push_cast <;> rfl
  rwa [he'] at he

end FQHEResearch.ChargedB09
