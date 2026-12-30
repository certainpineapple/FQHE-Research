import FQHEResearch.StaticD03Polar

/-! Four normalized energies in the separated-block coordinates. -/

namespace FQHEResearch.StaticD03.Block
open Filter Topology
noncomputable section

variable {ι κ ι₀ κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype ι₀] [Fintype κ₀]
  (A : Block ι) (B : Block κ) (U : Block ι₀) (V : Block κ₀)
  (E₁₁ : Exterior (ι → κ → ℝ)) (E₁₀ : Exterior (ι → κ₀ → ℝ))
  (E₀₁ : Exterior (ι₀ → κ → ℝ)) (E₀₀ : Exterior (ι₀ → κ₀ → ℝ))

def mixed (n : ℕ) := polar A B E₁₁ n - polar A V E₁₀ n -
  polar U B E₀₁ n + polar U V E₀₀ n

/-- The mixed difference in terms of the full four infima, allowing
different exterior spaces in different total angular momentum sectors. -/
theorem mixed_limit (hp : Strict (A.contact 0)) (hb : B.HasZeroLift)
    (hu : U.contact 0 U.input = 0) (hv : V.contact 0 V.input = 0) :
    Tendsto (mixed A B U V E₁₁ E₁₀ E₀₁ E₀₀) atTop (𝓝 (plane A B - A.alone)) := by
  have h := (((polar_limit A B E₁₁ hp).sub (polar_limit A V E₁₀ hp)).sub
    (polar_zero U B E₀₁ (U.zero_lift hu) hb)).add
    (polar_zero U V E₀₀ (U.zero_lift hu) (V.zero_lift hv))
  rw [plane_passive A V hp hv, sub_zero, add_zero] at h
  exact h

theorem mixed_positive_limit (hp : Strict (A.contact 0)) (hb : B.HasZeroLift)
    (hbare : 0 < B.contact 0 B.input)
    (hu : U.contact 0 U.input = 0) (hv : V.contact 0 V.input = 0) :
    ∃ δ > 0, Tendsto (mixed A B U V E₁₁ E₁₀ E₀₁ E₀₀) atTop (𝓝 δ) :=
  ⟨_, plane_gap A B hp hbare, mixed_limit A B U V E₁₁ E₁₀ E₀₁ E₀₀ hp hb hu hv⟩

end
end FQHEResearch.StaticD03.Block