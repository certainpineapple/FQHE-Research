import FQHEResearch.JainA08RootBounds
import FQHEResearch.JainA02PhysicalH0

/-! Paper I, §21. Prefix bounds for the actual H₀ cluster cutoffs. -/

namespace FQHEResearch.JainA08Root
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainActualSubsetDegree

variable {n p k : ℕ}

private theorem subsetMinimum_small (hp : 1 ≤ p) (hk : 2 ≤ k) (hk5 : k ≤ 5) :
    subsetMinimum p k = cutoff p k + k := by
  obtain rfl | rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  all_goals
    simp [subsetMinimum, JainRowSaturation.shiftedRow, Finset.sum_range_succ, cutoff]
    omega

theorem prefix_root_small (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hk : 2 ≤ k) (hk5 : k ≤ 5) (hkn : k ≤ 2*n) :
    prefixSum (root n p) k = cutoff p k + (if k+1 = 2*n then 1 else 0) := by
  have h := prefix_root_correction hn hp hkn
  rw [subsetMinimum_small hp hk hk5] at h
  split_ifs at h ⊢ <;> omega

theorem cutoff_le_prefix_root (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hk : 2 ≤ k) (hk5 : k ≤ 5) (hkn : k ≤ 2*n) :
    cutoff p k ≤ prefixSum (root n p) k := by
  rw [prefix_root_small hn hp hk hk5 hkn]
  exact Nat.le_add_right _ _

/-- The third prefix at N=4 exceeds the three-body threshold by one. -/
theorem prefix_root_four_three (hp : 1 ≤ p) :
    prefixSum (root 2 p) 3 = cutoff p 3 + 1 := by
  rw [prefix_root_small (by decide) hp (by decide) (by decide) (by decide), if_pos rfl]

/-- The fifth prefix at N=6 exceeds the five-body threshold by one. -/
theorem prefix_root_six_five (hp : 1 ≤ p) :
    prefixSum (root 3 p) 5 = cutoff p 5 + 1 := by
  rw [prefix_root_small (by decide) hp (by decide) (by decide) (by decide), if_pos rfl]

end FQHEResearch.JainA08Root
