import FQHEResearch.ChargedB06SpinSum
import FQHEResearch.ChargedB06Difference

/-! Orthogonal irreducible decompositions of the original kernel,
the projected image, and the remaining fifteen states. Each entry
stands for a full ladder with its actual Casimir and magnetic levels. -/

namespace FQHEResearch.ChargedB06
open Shell

variable {p : ℕ} {g : ℕ → ℝ} {g6 : ℝ}
variable (hp : 1 ≤ p) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)

include hp

theorem cf_decomposition : SpinSum [4,4,3,2,2,2,1,0,0] (cf p) := by
  apply decompose_spins (b:=28*p+12) (by omega) _ (cf_invariant hp)
  · exact cf_dimension hp
  intro l hl
  have hu : l ≤ 4 := by simp at hl; omega
  refine ⟨by omega,?_⟩
  rw [cf_spins hp l hu]
  obtain ⟨a,b,c,d,e⟩ := two_level_spins
  interval_cases l <;> simp only [a,b,c,d,e] <;> decide

include hg hg6

theorem seven_decomposition : SpinSum [2,1,0,0] (seven p g g6) := by
  apply decompose_spins (b:=21*p+7) (by omega) _ (kernel_invariant hg hg6)
  · exact seven_dimension hp hg hg6
  intro l hl
  have hu : l ≤ 2 := by simp at hl; omega
  refine ⟨by omega,?_⟩
  rw [seven_spin hp hg hg6 l hu]
  obtain ⟨a,b,c⟩ := seven_multiplicities p hp
  interval_cases l <;> norm_num only [Nat.reduceSub,a,b,c] <;> decide

theorem eight_decomposition : SpinSum [4,4,3,2,2,2,2,2,1,1,0,0,0,0] (eight p g g6) := by
  apply decompose_spins (b:=28*p+12) (by omega) _ (kernel_invariant hg hg6)
  · exact eight_dimension hp hg hg6
  intro l hl
  have hu : l ≤ 4 := by simp at hl; omega
  refine ⟨by omega,?_⟩
  rw [eight_spin hp hg hg6 l hu]
  obtain ⟨a,b,c,d,e⟩ := eight_multiplicities p hp
  interval_cases l <;> norm_num only [Nat.reduceSub,a,b,c,d,e] <;> decide

theorem remainder_decomposition : SpinSum [2,2,1,0,0] (remainder p g g6) := by
  apply decompose_spins (b:=28*p+12) (by omega) _ (remainder_invariant hp hg hg6)
  · exact remainder_dimension hp hg hg6
  intro l hl
  have hu : l ≤ 2 := by simp at hl; omega
  refine ⟨by omega,?_⟩
  obtain ⟨a,b,c,_⟩ := remainder_spins hp hg hg6
  interval_cases l <;> simp only [a,b,c] <;> decide

end FQHEResearch.ChargedB06
