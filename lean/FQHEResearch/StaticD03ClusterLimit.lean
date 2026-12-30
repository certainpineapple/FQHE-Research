import FQHEResearch.StaticD03Mixed
import FQHEResearch.StaticD03Frame

/-! D.7–D.11 in pole-local coordinates. The three-particle degree and
statistics force definiteness. The two-particle zero lift is constructed
explicitly, so no equality of variational energies is a hypothesis. -/

namespace FQHEResearch.StaticD03.Plane
open Block Filter Topology
noncomputable section

variable {ι κ ι₀ κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype ι₀] [Fintype κ₀]
  {A : Block ι} {B : Block κ} {U : Block ι₀} {V : Block κ₀}

/-- The four Vandermonde inputs of (D.7), up to normalization. -/
structure Inputs (l : ℕ) (A : Block ι) (B : Block κ) (U : Block ι₀) (V : Block κ₀) where
  north : Frame l 2 (3*l) A
  south : Frame l 1 l B
  northHigh : Frame l 2 (3*(l+2)) U
  southHigh : Frame l 1 (l+2) V
  activeNorth : north.wave A.input = pure (vandermonde^l)
  activeSouth : south.wave B.input = pure (delta^l)
  passiveNorth : northHigh.wave U.input = pure (vandermonde^(l+2))
  passiveSouth : southHigh.wave V.input = pure (delta^(l+2))
  low : ∀ x, project (south.wave x) = delta^l ↔ x ∈ fixed B.low B.input

theorem cluster_limit {l : ℕ} (I : Inputs l A B U V)
    (E₁₁ : Exterior (ι → κ → ℝ)) (E₁₀ : Exterior (ι → κ₀ → ℝ))
    (E₀₁ : Exterior (ι₀ → κ → ℝ)) (E₀₀ : Exterior (ι₀ → κ₀ → ℝ)) :
    0 < plane A B - A.alone ∧
    Tendsto (mixed A B U V E₁₁ E₁₀ E₀₁ E₀₀) atTop (𝓝 (plane A B - A.alone)) := by
  have hu : U.contact 0 U.input = 0 := by
    rw [I.northHigh.kernel, I.passiveNorth]
    exact inactive_triple l
  have hv : V.contact 0 V.input = 0 := by
    rw [I.southHigh.kernel, I.passiveSouth]
    exact inactive_pair l
  exact ⟨plane_gap A B I.north.trimer (I.south.pair_bare I.activeSouth),
    mixed_limit A B U V E₁₁ E₁₀ E₀₁ E₀₀ I.north.trimer
      (I.south.pair_lift fun x => (I.low x).mp) hu hv⟩

end
end FQHEResearch.StaticD03.Plane