import FQHEResearch.JainA05RankStabilityBasis
import Mathlib.Analysis.SpecificLimits.RCLike

/-! Paper I, §12. In a fixed finite polynomial truncation let Z denote
multiplication by the centre of mass and R the matrix of
(1/k) ∑ᵢ zᵢ² ∂ᵢ. The normalized lowering operator is Z - (1/Nφ) R.
Each descendant column may have its own highest weight and height. -/

open Filter Matrix
open scoped Topology
namespace FQHEResearch.JainA05RankStability

structure Frame (X 𝕜 : Type*) where
  Z : Matrix X X 𝕜
  R : Matrix X X 𝕜
  height : X → ℕ
  highest : X → X → 𝕜

namespace Frame

variable {𝕜 X : Type*} [Fintype X] [DecidableEq X] (F : Frame X 𝕜)

section Parameter

variable [NontriviallyNormedField 𝕜]

noncomputable def columns (ε : 𝕜) : Matrix X X 𝕜 :=
  Matrix.of fun i j => ((F.Z - ε • F.R) ^ F.height j *ᵥ F.highest j) i

noncomputable def plane : Matrix X X 𝕜 :=
  Matrix.of fun i j => (F.Z ^ F.height j *ᵥ F.highest j) i

theorem columns_zero : F.columns 0 = F.plane := by
  simp [columns, plane]

theorem continuous_columns : Continuous F.columns := by
  have h : Continuous (fun ε : 𝕜 => F.Z - ε • F.R) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  apply continuous_matrix
  intro i j
  have hj : Continuous (fun ε : 𝕜 => (F.Z - ε • F.R) ^ F.height j *ᵥ F.highest j) :=
    (h.pow _).matrix_mulVec continuous_const
  exact (continuous_apply i).comp hj

end Parameter

variable [RCLike 𝕜]

noncomputable def sphere (Nφ : ℕ) : Matrix X X 𝕜 := F.columns (Nφ : 𝕜)⁻¹

theorem sphere_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun n => F.sphere (φ n)) atTop (𝓝 F.plane) := by
  have h := (F.continuous_columns.tendsto 0).comp
    ((RCLike.tendsto_inverse_atTop_nhds_zero_nat 𝕜).comp hφ)
  rw [F.columns_zero] at h
  exact h

end Frame

/-- The actual closed-shell flux diverges even with n restricted to
all shells above a fixed threshold. -/
theorem flux_tendsto (p : ℕ) :
    Tendsto (fun n : ℕ => p*(2*n-1)+n-2) atTop atTop := by
  refine tendsto_atTop.2 fun b => (eventually_ge_atTop (b+2)).mono ?_
  intro n hn
  dsimp only
  omega

section Transfer

variable {𝕜 X Y D J : Type*} [RCLike 𝕜]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (U : Frame Y 𝕜) (V : Frame X 𝕜)
  (L : Matrix Y X 𝕜 →ₗ[𝕜] (D → 𝕜)) (B : J → Matrix Y X 𝕜)

theorem sphere_measurement_tendsto (p : ℕ) (hv : IsUnit V.plane) (d : D) (j : J) :
    Tendsto (fun n : ℕ =>
      measurement L B (U.sphere (p*(2*n-1)+n-2)) (V.sphere (p*(2*n-1)+n-2)) d j)
      atTop (𝓝 (measurement L B U.plane V.plane d j)) :=
  measurement_tendsto L B (U.sphere_tendsto (flux_tendsto p))
    (V.sphere_tendsto (flux_tendsto p)) hv d j

/-- A fixed collection of planar tests can be used on every sufficiently
large sphere. The input and output descendant bases may be different. -/
theorem sphere_threshold [Fintype J] [Fintype D] (p : ℕ)
    (hu : IsUnit U.plane) (hv : IsUnit V.plane)
    (hP : ∀ x : J → 𝕜, L (U.plane * (∑ j, x j • B j) * V.plane⁻¹) = 0 → x = 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, let Nφ := p*(2*n-1)+n-2
      IsUnit (U.sphere Nφ) ∧ IsUnit (V.sphere Nφ) ∧
        ∀ x : J → 𝕜,
          L (U.sphere Nφ * (∑ j, x j • B j) * (V.sphere Nφ)⁻¹) = 0 → x = 0 :=
  eventually_atTop.mp (eventually_separates L B (U.sphere_tendsto (flux_tendsto p))
    (V.sphere_tendsto (flux_tendsto p)) hu hv hP)

end Transfer

end FQHEResearch.JainA05RankStability
