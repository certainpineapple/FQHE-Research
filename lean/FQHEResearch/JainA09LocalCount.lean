import FQHEResearch.JainA09Rank
import FQHEResearch.JainA09Numbers
import FQHEResearch.JainA09Multiplets

/-! Paper I, §28. The number of six-body multiplets excluded
at flux 26 counts copies, not magnetic components. -/

namespace FQHEResearch.JainA09LocalCount
open FQHEResearch Module
open JainA01LocalRieszDirection JainA09Rank JainA09Peaks JainA09Descendants
open JainA09Kernels JainA09Numbers JainA09Multiplicity JainA09Multiplets
open JainA09Exchange

theorem rot_threshold (M : ℕ) (hm : 12 ≤ M) :
    finrank ℂ (highest Finset.univ (rotKernel 2 M) 33) = 2 := by
  have hp : 1 ≤ 2 := by decide
  have hw : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1:ℝ) := fun _ _ _ => one_pos
  have ht : 2*sixCut 2 ≤ 6*M := by unfold sixCut; omega
  change finrank ℂ (highest Finset.univ (rotKernel 2 M) (sixCut 2)) = 2
  rw [threshold _ _ hw one_pos hp ht]
  exact threshold_rank _ _ hw one_pos hp hm

theorem rot_below (M : ℕ) (hm : 11 ≤ M) (m : ℕ) (hl : m < 33) :
    finrank ℂ (highest Finset.univ (rotKernel 2 M) m) = 0 := by
  have ht : 2*sixCut 2 ≤ 6*M := by unfold sixCut; omega
  rw [below_empty Finset.univ_nonempty (rot_high (by decide : 1 ≤ 2) ht) hl,finrank_bot]

theorem rejected :
    (∑ m ∈ Finset.range 34, (finrank ℂ (freePeak 26 m) -
      finrank ℂ (highest Finset.univ (rotKernel 2 26) m))) = 197 := by
  obtain ⟨a,b⟩ := example_peaks
  have hh : ∑ m ∈ Finset.range 33, (finrank ℂ (freePeak 26 m) -
      finrank ℂ (highest Finset.univ (rotKernel 2 26) m)) = 163 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) a
    intro m hm
    rw [rot_below 26 (by decide) m (Finset.mem_range.mp hm),Nat.sub_zero]
  rw [Finset.sum_range_succ,hh,b,rot_threshold 26 (by decide)]

theorem permitted_above (M m : ℕ) (hm : 11 ≤ M) (ht : 33 < m) :
    highest Finset.univ (rotKernel 2 M) m = freePeak M m :=
  rot_above (by decide) (by unfold sixCut; omega) ht

end FQHEResearch.JainA09LocalCount
