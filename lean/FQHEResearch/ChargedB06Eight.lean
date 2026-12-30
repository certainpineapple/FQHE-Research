import FQHEResearch.ChargedB06EightHigh
import FQHEResearch.ChargedB06EightMiddle
import FQHEResearch.ChargedB06D39
import FQHEResearch.ChargedB06D40

/-! B.30 and the first line of B.31, in the residual coefficient model.
At spin one and zero the spectator sum would exceed twice the flux. -/

namespace FQHEResearch.ChargedB06

theorem eight_before :
    Module.finrank ℂ (highest 8 10 36) = 4 ∧
    Module.finrank ℂ (highest 8 10 37) = 2 ∧
    Module.finrank ℂ (highest 8 10 38) = 6 ∧
    Module.finrank ℂ (highest 8 10 39) = 2 ∧
    Module.finrank ℂ (highest 8 10 40) = 4 :=
  ⟨D36.verified.dimension, D37.verified.dimension, D38.verified.dimension,
    D39.verified.dimension, D40.verified.dimension⟩

theorem eight_multiplicities (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (sector 8 10 36 p) = 2 ∧
    Module.finrank ℂ (sector 8 10 37 p) = 1 ∧
    Module.finrank ℂ (sector 8 10 38 p) = 5 ∧
    Module.finrank ℂ (sector 8 10 39 p) = 2 ∧
    Module.finrank ℂ (sector 8 10 40 p) = 4 := by
  refine ⟨eight_high p hp, eight_three p hp, eight_two p, ?_, ?_⟩
  · rw [no_spectators p (by decide +kernel)]
    exact D39.verified.dimension
  · rw [no_spectators p (by decide +kernel)]
    exact D40.verified.dimension

theorem eight_count (p : ℕ) (hp : 1 ≤ p) :
    9 * Module.finrank ℂ (sector 8 10 36 p) +
    7 * Module.finrank ℂ (sector 8 10 37 p) +
    5 * Module.finrank ℂ (sector 8 10 38 p) +
    3 * Module.finrank ℂ (sector 8 10 39 p) +
        Module.finrank ℂ (sector 8 10 40 p) = 60 := by
  obtain ⟨h₄,h₃,h₂,h₁,h₀⟩ := eight_multiplicities p hp
  rw [h₄,h₃,h₂,h₁,h₀]

end FQHEResearch.ChargedB06
