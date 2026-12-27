import FQHEResearch.PairedH01Cusp
import FQHEResearch.PairedH01Rank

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
open FQHEResearch.JainA02OriginalEq13

/-- Each enabled spectator probe occurs as an actual row in the
annihilator. The two counts are k/2 and (k-1)/2 for n=k+3. -/
theorem ordinary_rows (k p : ℕ) (hp : 0 < p) (t : Parameter) (j : Fin (k/2)) :
    ∃ L ∈ (kernel k p t).dualAnnihilator, sectionMap k p hp L = ordinaryFactor t * T^j.val := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ r =>
    have hj : 1+2*j.val ≤ r := by have h := j.isLt; omega
    exact ⟨_, weighted_mem r p t _, ordinary_section r p j.val hp t hj⟩

theorem critical_rows (k p : ℕ) (hp : 0 < p) (j : Fin ((k-1)/2)) :
    ∃ L ∈ (kernel k p critical).dualAnnihilator,
      sectionMap k p hp L = criticalFactor * T^j.val := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ r =>
    have hj : 2+2*j.val ≤ r := by have h := j.isLt; omega
    exact ⟨_, weighted_mem r p critical _, critical_section r p j.val hp hj⟩

/-- k+3 = n is odd and at least five. -/
def coexist (k : ℕ) (t : Parameter) : Prop := t = critical ∧ 2 ≤ k ∧ k % 2 = 0

theorem coexist_iff (k : ℕ) (t : Parameter) :
    coexist k t ↔ t = some (2/3) ∧ 10 ≤ N k + 1 ∧ ∃ j : ℕ, N k + 1 = 4*j + 2 := by
  rw [count_eq]
  unfold coexist critical
  constructor
  · rintro ⟨rfl,hk,he⟩
    exact ⟨rfl, by omega, (k+2)/2, by omega⟩
  · rintro ⟨rfl,hk,j,hj⟩
    exact ⟨rfl, by omega, by omega⟩

theorem upper_critical (k p : ℕ) (hp : 0 < p) :
    Module.finrank ℂ (kernel k p critical) + (1+(k-1)/2) ≤ (k+4)/2 := by
  choose L hl hs using critical_rows k p hp
  exact rank_bound k p _ hp critical criticalFactor criticalFactor_ne
    _ (last_mem k p critical) (last_critical k p hp) L hl hs

theorem upper_one (k p : ℕ) (hp : 0 < p) (t : Parameter) (h : ¬ coexist k t) :
    Module.finrank ℂ (kernel k p t) ≤ 1 := by
  by_cases ht : t = critical
  · subst t
    have he : ¬ (2 ≤ k ∧ k % 2 = 0) := fun he => h ⟨rfl, he⟩
    have hu := upper_critical k p hp
    omega
  · choose L hl hs using ordinary_rows k p hp t
    have hu := rank_bound k p _ hp t _ (ordinaryFactor_ne t ht) _
      (last_mem k p t) (last_ordinary k p hp t) L hl hs
    omega

theorem ordinary_line (k p : ℕ) (hp : 0 < p) (t : Parameter) (h : ¬ coexist k t) :
    kernel k p t = Submodule.span ℂ {regular k p hp t} := by
  letI := finiteW k p hp
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (regular_mem k p hp t)
  · rw [finrank_span_singleton (regular_ne k p hp t)]
    exact upper_one k p hp t h

end FQHEResearch.PairedH01
