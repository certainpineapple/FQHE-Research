import FQHEResearch.PairedH04Boundary
import FQHEResearch.PairedH01Spectators
import FQHEResearch.PairedH01Projective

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

open FQHEResearch.JainA04Original
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainTargetTransportActual
open Polynomial

/-- The R at the start of the outer probe fixes the seventh exponent.
There is no restriction on the spectator coefficients in a general slice. -/
theorem probe_seventh (r p j : ℕ) (hj : 1+2*j ≤ r) (z : Fin r → Bool)
    (hz : outerWeight p (outerProbe r j hj) z ≠ 0) :
    spectatorExp p z (seventh (by omega : 4 ≤ r+4)) = 6*p+2 := by
  let i : Fin r := ⟨0,by omega⟩
  have hv : outerProbe r j hj i = false := rfl
  have hi : z i = false := by
    cases he : z i
    · rfl
    · exact (hz (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [localRD,hv,he]))).elim
  have ha : 0 < 3 ∧ 3 < r+2+1 := by omega
  have hw : physicalWord (extendWord (prefixWord false false z))
      (⟨3,by omega⟩ : Fin (r+4)) = false := by
    simp only [physicalWord, active, ha, decide_true, if_true, extendWord, dif_pos ha]
    exact hi
  change p*(2*3)+3+(if physicalWord (extendWord (prefixWord false false z))
    (⟨3,by omega⟩ : Fin (r+4)) then 1 else 0)-1 = 6*p+2
  rw [hw]
  simp
  omega

theorem probe_sections (r p j : ℕ) (hp : 0 < p) (hj : 1+2*j ≤ r) :
    let L := fun a b => sectionMap (r+1) p hp (weightedPrefix r p a b (outerProbe r j hj))
    L false false = X^2*T^j ∧ L false true = X^2*T^(j+1) ∧ L true true = X^2*T^j*C 12 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> apply section_unique_values <;> intro q <;>
    rw [section_eval,weightedPrefix_value r p q hp] <;>
    unfold outerProbe <;> rw [raw_prefix_list]
  · change (rawList (parameter ((q+1:ℕ):ℝ)) (prefixA ++ drBlocks j ++ List.replicate (r-1-2*j) false) : ℂ) = _
    rw [(Eq26_raw _ _ _).1]
    push_cast
    rw [show (parameter ((q:ℝ)+1):ℂ) = physicalParameter q by
      simpa only [Nat.cast_add,Nat.cast_one] using physicalParameter_eq q]
    simp only [T,eval_mul,eval_pow,eval_X,eval_sub,eval_C]
    ring
  · change (rawList (parameter ((q+1:ℕ):ℝ)) (prefixB ++ drBlocks j ++ List.replicate (r-1-2*j) false) : ℂ) = _
    rw [(Eq26_raw _ _ _).2.1]
    push_cast
    rw [show (parameter ((q:ℝ)+1):ℂ) = physicalParameter q by
      simpa only [Nat.cast_add,Nat.cast_one] using physicalParameter_eq q]
    simp only [T,eval_mul,eval_pow,eval_X,eval_sub,eval_C,pow_succ]
    ring
  · change (rawList (parameter ((q+1:ℕ):ℝ)) (prefixC ++ drBlocks j ++ List.replicate (r-1-2*j) false) : ℂ) = _
    rw [(Eq26_raw _ _ _).2.2]
    push_cast
    rw [show (parameter ((q:ℝ)+1):ℂ) = physicalParameter q by
      simpa only [Nat.cast_add,Nat.cast_one] using physicalParameter_eq q]
    simp only [T,eval_mul,eval_pow,eval_X,eval_sub,eval_C]
    ring

theorem probe_zero (r p j : ℕ) (hj : 1+2*j ≤ r) (a b : Bool)
    (w : W (r+1) p)
    (h : ∀ m : Block (r+4) false → ℕ, m (seventh (by omega : 4 ≤ r+4)) = 6*p+2 →
        prefixCoeff (r+1) p m a b w = 0) :
    weightedPrefix r p a b (outerProbe r j hj) w = 0 := by
  simp only [weightedPrefix,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : outerWeight p (outerProbe r j hj) z = 0
  · simp [hz]
  · rw [h _ (probe_seventh r p j hj z hz),smul_zero]

end FQHEResearch.PairedH04
