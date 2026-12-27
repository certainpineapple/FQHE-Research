import FQHEResearch.PairedH01Critical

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
open FQHEResearch.JainA01SixBoundary

/-- All-D spectators, including the empty six-electron case. -/
noncomputable def lastRow : (k p : ℕ) → Parameter → Module.Dual ℂ (W k p)
  | 0, p, t => row 0 p t noSpectator
  | r+1, p, t => weighted r p t (fun _ => true)

theorem last_mem (k p : ℕ) (t : Parameter) :
    lastRow k p t ∈ (kernel k p t).dualAnnihilator := by
  cases k with
  | zero =>
    apply (Submodule.mem_dualAnnihilator _).mpr
    exact fun w hw => (kernel_iff _ _ _ _).mp hw noSpectator
  | succ r => exact weighted_mem r p t _

noncomputable def lastWeight : ℕ → Parameter → ℂ
  | 0, t => beta t
  | r+1, t => alpha t * (-2:ℂ)^r * ((r:ℂ)+1) + beta t * (-2:ℂ)^(r+1) * ((r:ℂ)+2)

theorem last_section (k p : ℕ) (hp : 0 < p) (t : Parameter) :
    sectionMap k p hp (lastRow k p t) =
      C (lastWeight k t)*X^2 + C (gamma t * (-2:ℂ)^(k+1))*(C (2*((k:ℂ)+3))*X-4) := by
  apply section_unique_values
  intro q
  rw [section_eval]
  cases k with
  | zero =>
    obtain ⟨ha,hb,hc⟩ := six_measure_values p q hp noSpectator
    simp only [lastRow, row, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha,hb,hc]
    simp [lastWeight]
    ring
  | succ r =>
    rw [lastRow, weighted_value r p q hp, Eq28_RA, Eq28_RB, Eq28_RC]
    push_cast
    have he : (parameter ((q:ℝ)+1):ℂ) = physicalParameter q := by
      simpa only [Nat.cast_add, Nat.cast_one] using physicalParameter_eq q
    rw [he]
    simp [lastWeight]
    ring

theorem lastWeight_zero (k : ℕ) : lastWeight k (some 0) ≠ 0 := by
  cases k with
  | zero => norm_num [lastWeight, beta]
  | succ r =>
    have he : lastWeight (r+1) (some 0) = 16*(-2:ℂ)^r := by
      rw [lastWeight, alpha, beta, pow_succ]
      ring
    rw [he]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

theorem last_nonzero (k p : ℕ) (hp : 0 < p) (t : Parameter) (ht : t ≠ some 0) :
    (sectionMap k p hp (lastRow k p t)).eval 0 ≠ 0 := by
  have hg : gamma t ≠ 0 := by
    cases t with
    | none => exact one_ne_zero
    | some x => exact pow_ne_zero _ (fun he => ht (congrArg some he))
  rw [last_section]
  simp [hg]

theorem last_ordinary (k p : ℕ) (hp : 0 < p) (t : Parameter) :
    ¬ ordinaryFactor t ∣ sectionMap k p hp (lastRow k p t) := by
  rintro ⟨g,hg⟩
  by_cases ht : t = some 0
  · subst t
    rw [last_section, ordinaryFactor, gamma] at hg
    have he : C (lastWeight k (some 0)) = C (12*0-8)*(C 0-X)*g := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=ℂ)))
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, map_zero, add_zero,
        mul_assoc, mul_comm, mul_left_comm] using hg
    apply lastWeight_zero k
    simpa using congrArg (fun f : ℂ[X] => f.eval 0) he
  · apply last_nonzero k p hp t ht
    rw [hg, eval_mul]
    cases t <;> simp [ordinaryFactor]

theorem last_critical (k p : ℕ) (hp : 0 < p) :
    ¬ criticalFactor ∣ sectionMap k p hp (lastRow k p critical) := by
  rintro ⟨g,hg⟩
  apply last_nonzero k p hp critical (by norm_num [critical])
  rw [hg]
  simp [criticalFactor]

end FQHEResearch.PairedH01
