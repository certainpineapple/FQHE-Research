import FQHEResearch.PairedH01Contact

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainA02OriginalEq13

variable (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0)

include hp hk

noncomputable def branches : Fin 2 → W k p :=
  ![regular k p hp critical, pairedState k p hp hk]

/-- X² is nonzero on Y(2/3) and vanishes on the paired line Y(∞)
when n ≥ 5. -/
theorem branches_independent (hl : 2 ≤ k) :
    LinearIndependent ℂ (branches k p hp hk) := by
  apply linearIndependent_fin2.mpr
  refine ⟨pairedState_ne k p hp hk, ?_⟩
  intro a ha
  have hin : regular k p hp critical ∈ kernel k p none := by
    change a • pairedState k p hp hk = regular k p hp critical at ha
    rw [← ha]
    exact Submodule.smul_mem _ _ (paired_both k p hp hk).2
  rw [ordinary_line k p hp none (by simp [coexist,critical]),
    Submodule.mem_span_singleton] at hin
  obtain ⟨c,hc⟩ := hin
  obtain ⟨L,hL⟩ := realize k p hp _ (power_section _ _ 2 le_rfl (by omega))
  have he := congrArg L hc
  rw [map_smul, regular_apply, regular_apply, hL] at he
  change c * (X^2 : ℂ[X]).coeff ((k+4)/2) = (X^2 : ℂ[X]).eval (2/3) at he
  norm_num [coeff_X_pow, show (k+4)/2 ≠ 2 by omega] at he

theorem branches_dimension (hl : 2 ≤ k) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (branches k p hp hk))) = 2 := by
  simpa using finrank_span_eq_card (branches_independent k p hp hk hl)

theorem coexistence_span (hl : 2 ≤ k) :
    kernel k p critical = Submodule.span ℂ (Set.range (branches k p hp hk)) := by
  letI := finiteW k p hp
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact regular_mem k p hp critical
    · exact (paired_both k p hp hk).1
  · rw [branches_dimension k p hp hk hl]
    have h := upper_critical k p hp
    omega

omit hk in
theorem dimension_one (t : Parameter) (h : ¬ coexist k t) :
    Module.finrank ℂ (kernel k p t) = 1 := by
  rw [ordinary_line k p hp t h, finrank_span_singleton (regular_ne k p hp t)]

theorem dimension_two (hl : 2 ≤ k) :
    Module.finrank ℂ (kernel k p critical) = 2 := by
  rw [coexistence_span k p hp hk hl, branches_dimension k p hp hk hl]

end FQHEResearch.PairedH01
