import FQHEResearch.PairedH04Seven
import FQHEResearch.PairedH01Basis

open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.PairedH01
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
open FQHEResearch.JainRDInternalCoordinates

open Polynomial

/-- A single RR probe followed by D spectators works also when
there are no interior spectators (eight electrons). -/
theorem regular_RR (k p : ℕ) (hp : 0 < p) (hk : 1 ≤ k) :
    ∃ m, measureA k p m (regular k p hp critical) ≠ 0 := by
  cases k with
  | zero => omega
  | succ r =>
    let L := weightedPrefix r p false false (fun _ => true)
    have hL : sectionMap (r+1) p hp L = X^2 * C ((-2:ℂ)^r * ((r:ℂ)+1)) := by
      apply section_unique_values
      intro q
      unfold L
      rw [section_eval,weightedPrefix_value r p q hp,Eq28_RA]
      push_cast
      rw [show (parameter ((q:ℝ)+1):ℂ) = physicalParameter q by
        simpa only [Nat.cast_add,Nat.cast_one] using physicalParameter_eq q]
      simp only [eval_mul,eval_pow,eval_X,eval_C]
      ring
    by_contra! hz
    have he : L (regular (r+1) p hp critical) = 0 := by
      simp only [L,weightedPrefix,LinearMap.sum_apply,LinearMap.smul_apply,
        prefixCoeff_A,hz,smul_zero,Finset.sum_const_zero]
    rw [regular_apply,hL] at he
    change (X^2 * C ((-2:ℂ)^r * ((r:ℂ)+1))).eval (2/3) = 0 at he
    rw [eval_mul,eval_pow,eval_X,eval_C] at he
    have hn : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn)) he

theorem probe_top (j : ℕ) :
    (X^2*T^(j+1)).coeff (j+3) ≠ 0 := by
  have ht : T ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (X_sub_C_ne_zero _)))
  have hd : T.natDegree = 1 := by
    rw [T,← neg_sub,natDegree_neg,natDegree_X_sub_C]
  have he : (X^2*T^(j+1)).natDegree = j+3 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ht),
      natDegree_X_pow,natDegree_pow,hd]
    omega
  rw [← he]
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ht))

/-- The highest-degree coefficient of R D R (D R)^j detects the
paired branch. The outer R fixes the seventh label in the contact. -/
theorem paired_RD (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) (hl : 2 ≤ k) :
    ∃ s : Seven k p, measureB k p s.m (pairedState k p hp hk) ≠ 0 := by
  cases k with
  | zero => omega
  | succ r =>
    let j := (r-1)/2
    have hj : 1+2*j ≤ r := by unfold j; omega
    let L := weightedPrefix r p false true (outerProbe r j hj)
    by_contra! hz
    have hL : L (pairedState (r+1) p hp hk) = 0 := by
      apply probe_zero
      intro m hm
      rw [prefixCoeff_B]
      exact hz ⟨by omega,m,hm⟩
    have hi := regular_mem (r+1) p hp none
    rw [paired_infinity (r+1) p hp hk,Submodule.mem_span_singleton] at hi
    obtain ⟨c,hc⟩ := hi
    have h : L (regular (r+1) p hp none) = 0 := by rw [← hc,map_smul,hL,smul_zero]
    have hb := (probe_sections r p j hp hj).2.1
    dsimp only at hb
    rw [regular_apply] at h
    unfold L at h
    rw [hb] at h
    change (X^2*T^(j+1)).coeff ((r+1+4)/2) = 0 at h
    rw [show (r+1+4)/2 = j+3 by unfold j; omega] at h
    exact probe_top j h

theorem seven_paired (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) (hl : 2 ≤ k) (t : ℂ) :
    ∃ s : Seven k p, sevenRow s t (pairedState k p hp hk) ≠ 0 := by
  obtain ⟨s,hs⟩ := paired_RD k p hp hk hl
  refine ⟨s,?_⟩
  simp [sevenRow,paired_A,paired_C,hs]

end FQHEResearch.PairedH04
