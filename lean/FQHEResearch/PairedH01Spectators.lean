import FQHEResearch.PairedH01Direction

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainA01SpectatorTestSections
open FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspShiftedPowers
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainLocalTransfer

/-- Common spectator contraction of the three physical rows. -/
noncomputable def weighted (r p : ℕ) (t : Parameter) (v : Fin r → Bool) :
    Module.Dual ℂ (W (r+1) p) :=
  ∑ z : Fin r → Bool, (outerWeight p v z : ℂ) • row (r+1) p t (spectatorExp p z)

theorem weighted_mem (r p : ℕ) (t : Parameter) (v : Fin r → Bool) :
    weighted r p t v ∈ (kernel (r+1) p t).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro w hw
  have h := (kernel_iff _ _ _ _).mp hw
  simp only [weighted, LinearMap.sum_apply, LinearMap.smul_apply, h, smul_zero,
    Finset.sum_const_zero]

theorem weighted_value (r p q : ℕ) (hp : 0 < p) (t : Parameter) (v : Fin r → Bool) :
    let x := parameter ((q+1:ℕ):ℝ)
    weighted r p t v (stateVec (r+1) p q) =
      alpha t * (rawRow x (prefixWord false false v):ℂ) +
      beta t * (rawRow x (prefixWord false true v):ℂ) +
      gamma t * (rawRow x (prefixWord true true v):ℂ) := by
  dsimp only
  rw [← weightedPrefix_value r p q hp false false v,
    ← weightedPrefix_value r p q hp false true v,
    ← weightedPrefix_value r p q hp true true v]
  unfold weighted weightedPrefix
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [prefixCoeff_A, prefixCoeff_B, prefixCoeff_C_state (r+1) p q hp]
  simp only [row, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

noncomputable def ordinaryFactor : Parameter → ℂ[X]
  | none => C 12 * X^2
  | some t => C (12*t-8) * (C t-X) * X^2

theorem ordinary_section (r p j : ℕ) (hp : 0 < p) (t : Parameter) (hj : 1+2*j ≤ r) :
    sectionMap (r+1) p hp (weighted r p t (outerProbe r j hj)) =
      ordinaryFactor t * T^j := by
  apply section_unique_values
  intro q
  rw [section_eval, weighted_value r p q hp]
  let x := parameter ((q+1:ℕ):ℝ)
  obtain ⟨ha,hb,hc⟩ := Eq26_raw x j (r-1-2*j)
  unfold outerProbe
  rw [raw_prefix_list, raw_prefix_list, raw_prefix_list]
  change alpha t * (rawList x (prefixA ++ drBlocks j ++ List.replicate (r-1-2*j) false) : ℂ) +
    beta t * (rawList x (prefixB ++ drBlocks j ++ List.replicate (r-1-2*j) false) : ℂ) +
    gamma t * (rawList x (prefixC ++ drBlocks j ++ List.replicate (r-1-2*j) false) : ℂ) = _
  rw [ha,hb,hc]
  push_cast
  rw [show (x:ℂ) = physicalParameter q from physicalParameter_eq q]
  cases t <;> simp only [ordinaryFactor, alpha, beta, gamma, T, eval_mul, eval_sub,
    eval_pow, eval_X, eval_C] <;> ring

end FQHEResearch.PairedH01
