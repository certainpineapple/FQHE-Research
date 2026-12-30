import FQHEResearch.JainA09Comparison
import FQHEResearch.JainA01OriginalBoundary

/-! Paper I, §27. For the two small closed shells there are no
multiplets strictly above the threshold. -/

open MvPolynomial
namespace FQHEResearch.JainA09Boundary
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA09Internal
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Rule
open FQHEResearch.JainA09Direction
open FQHEResearch.JainA09Leading
open FQHEResearch.JainA09Spectator
open FQHEResearch.JainA09Minimum
open FQHEResearch.JainA09Budget
open FQHEResearch.JainA09Descent
open FQHEResearch.JainA01OriginalBoundary
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA09Width
open FQHEResearch.JainA09Comparison

variable {N M p t : ℕ} {S : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem above_empty (ho : o ∈ S) (ht : S.card*M < 2*t) :
    highRelativeSpan (M:=M) S t = ⊥ := by
  rw [← relative_equals_highest_sectors S o ho]
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  rw [relativeH_mem] at hx
  have hz : f = 0 := by
    apply Subtype.ext
    ext d
    rw [Submodule.coe_zero,coeff_zero]
    by_contra hn
    obtain ⟨hl,hu⟩ := relative_band ho f hx d hn
    omega
  rw [hz,map_zero]
  exact Submodule.zero_mem _

noncomputable def fourPeak (p : ℕ) : Submodule ℂ (H 3 M) :=
  peakSpace Finset.univ (6*p) ⊓ internal Finset.univ p

theorem four_rule (p : ℕ) :
    accepted Finset.univ (6*p) (fourPeak (M:=p*3) p) = internal Finset.univ p := by
  have he : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have ho := Finset.mem_univ (0 : Fin 4)
  unfold fourPeak
  rw [rotation_rule ho (by rw [he]; omega) (internal_invariant _ _),
    above_empty (t:=6*p+1) ho (by rw [he]; omega),bot_sup_eq,inf_eq_right]
  intro x hx
  rw [← relative_equals_highest_sectors _ _ ho]
  have hu : Finset.univ ∈ activeClusters 3 := by simp [activeClusters]
  have hh := (internal_mem _ _ _).mp hx _ hu (Finset.Subset.refl _) _ ho
  rw [he] at hh
  exact hh

theorem three_rule (p M : ℕ) (hm : M = 5*p+1) (x : H 5 M) :
    Passes p x ↔ x ∈ internal Finset.univ p ⊓ LinearMap.ker (QAt p Finset.univ) ∧
      x ∈ highRelativeSpan Finset.univ (sixCut p) := by
  have he : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
  have ho := Finset.mem_univ (0 : Fin 6)
  have ht : 2*sixCut p ≤ 6*M := by unfold sixCut; omega
  have hu : Passes p x ↔ x ∈ accepted Finset.univ (sixCut p) (sixPeak Finset.univ p) := by
    refine ⟨fun h => h _ he,?_⟩
    intro h S hs
    have hS := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (he.trans hs.symm).le
    rwa [hS]
  rw [hu,six_rule he ht,above_empty (t:=sixCut p+1) ho (by rw [he]; unfold sixCut; omega),bot_sup_eq,
    Submodule.mem_inf,and_comm]

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)

include hg hg6 in
theorem three_closed (hp : 0 < p) (hm : M = 5*p+1) (f : FluxSpace 5 M)
    (hs : Statistics p f.val) :
    Passes p (physicalEquiv _ _ f) ↔ originalH p g g6 (physicalEquiv _ _ f) = 0 := by
  refine ⟨fun hb => ?_,original_passes g g6 hg hg6 hp (by unfold sixCut; omega) hs⟩
  rw [originalH_zero_iff p g g6 hg hg6,H0_internal p g hg]
  exact ⟨((three_rule p M hm _).mp hb).1.1,passes_Q (by unfold sixCut; omega) hb⟩

include hg in
theorem four_closed (hp : 0 < p) (f : FluxSpace 3 (p*3)) (hs : Statistics p f.val) :
    physicalEquiv _ _ f ∈ accepted Finset.univ (6*p) (fourPeak p) ↔
      ∃ a : ℂ, f.val = a • nativeFour p := by
  rw [four_rule,← H0_internal p g hg,← originalH_four_eq_H0 p (p*3) g 1]
  exact original_Eq31_four p hp g 1 hg f hs

end FQHEResearch.JainA09Boundary
