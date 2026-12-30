import FQHEResearch.JainA09LocalCount
import FQHEResearch.JainA09HigherCounts

/-! Paper I, §28. Magnetic degeneracies at p = 2, N = 6,
Nφ = 12. The two actual kernels are different. -/

namespace FQHEResearch.JainA09Example
open FQHEResearch Module
open JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA09Descendants JainA09Kernels JainA09Invariant JainA09Peaks
open JainA09LocalCount JainA09Multiplets JainA09Numbers JainA09Rank JainA09HigherCounts

theorem magnetic_dimension (U : Submodule ℂ (H 5 12)) (hi : Invariant Finset.univ U)
    (hu : U ≤ highRelativeSpan Finset.univ 33) :
    finrank ℂ U = 7 * finrank ℂ (highest Finset.univ U 33) +
      5 * finrank ℂ (highest Finset.univ U 34) +
      3 * finrank ℂ (highest Finset.univ U 35) +
          finrank ℂ (highest Finset.univ U 36) := by
  let F := fun m => (72-2*m+1) * finrank ℂ (highest Finset.univ U m)
  have hh : ∑ m ∈ Finset.range 33, F m = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    unfold F
    rw [below_empty Finset.univ_nonempty hu (Finset.mem_range.mp hm),finrank_bot,mul_zero]
  rw [multiplet_dimension hi,show (Finset.univ : Finset (Fin (5+1))).card = 6 by decide]
  change ∑ m ∈ Finset.range (33+4), F m = _
  rw [Finset.sum_range_add,hh,zero_add,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change _ + 1 * finrank ℂ (highest Finset.univ U 36) = _
  rw [one_mul]

theorem rotation_dimension : finrank ℂ (rotKernel 2 12) = 36 := by
  obtain ⟨a,b,c⟩ := high_counts
  have hu := rot_high (M:=12) (p:=2) (by decide) (by decide)
  rw [magnetic_dimension (rotKernel 2 12) (rot_invariant (by decide)) hu,
    rot_threshold 12 (by decide),permitted_above 12 34 (by decide) (by decide),
    permitted_above 12 35 (by decide) (by decide),permitted_above 12 36 (by decide) (by decide),
    a,b,c]

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem original_dimension : finrank ℂ (fullKernel 2 12 g g6) = 28 := by
  obtain ⟨a,b,c⟩ := above_counts g g6 hg hg6
  have ht : finrank ℂ (highest Finset.univ (fullKernel 2 12 g g6) 33) = 2 :=
    threshold_rank g g6 hg hg6 (by decide) (by decide)
  have hu := full_high (M:=12) (p:=2) g g6 hg hg6 (by decide)
  rw [magnetic_dimension (fullKernel 2 12 g g6) (full_invariant g g6 hg hg6) hu,
    ht,a,b,c]

theorem one_extra_flux :
    finrank ℂ (rotKernel 2 12) = 36 ∧ finrank ℂ (fullKernel 2 12 g g6) = 28 ∧
      fullKernel 2 12 g g6 < rotKernel 2 12 := by
  have hh := original_dimension g g6 hg hg6
  refine ⟨rotation_dimension,hh,lt_of_le_of_ne (full_le_rot g g6 hg hg6 (by decide) (by decide)) ?_⟩
  intro he
  rw [he,rotation_dimension] at hh
  contradiction

end FQHEResearch.JainA09Example
