import FQHEResearch.ChargedB09ExteriorMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.ConjTranspose

namespace FQHEResearch.ChargedB09

noncomputable def sqrtGauge {k h : ℕ} (S : ExteriorRows k h) : ℂ :=
  (Real.sqrt ((configGauge S.val : ℕ):ℝ) : ℝ)

theorem sqrtGauge_ne {k h : ℕ} (S : ExteriorRows k h) : sqrtGauge S ≠ 0 := by
  have hp : 0 < (configGauge S.val : ℝ) := by exact_mod_cast configGauge_pos S.val
  unfold sqrtGauge
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hp))

theorem sqrtGauge_mul_self {k h : ℕ} (S : ExteriorRows k h) :
    sqrtGauge S * sqrtGauge S = (configGauge S.val : ℂ) := by
  have hp : (0:ℝ) ≤ configGauge S.val := by positivity
  unfold sqrtGauge
  exact_mod_cast (Real.mul_self_sqrt hp)

theorem sqrtGauge_star {k h : ℕ} (S : ExteriorRows k h) :
    star (sqrtGauge S) = sqrtGauge S := by simp [sqrtGauge]

/-- These are the original monomial matrices in the weighted
orthonormal Euclidean basis, via x_S ↦ √g_S x_S. -/
noncomputable def normalizedUp (k h : ℕ) : Matrix (ExteriorRows k h) (ExteriorRows k h) ℂ :=
  fun S T => sqrtGauge S * exteriorUpMatrix k h S T / sqrtGauge T

noncomputable def normalizedDown (k h : ℕ) : Matrix (ExteriorRows k h) (ExteriorRows k h) ℂ :=
  fun T S => sqrtGauge T * exteriorDownMatrix k h T S / sqrtGauge S

theorem normalized_adjoint_entry (k h : ℕ) (S T : ExteriorRows k h) :
    star (normalizedUp k h S T) = normalizedDown k h T S := by
  have hu := exterior_weighted_adjoint k h S T
  rw [← sqrtGauge_mul_self S,← sqrtGauge_mul_self T] at hu
  unfold normalizedUp normalizedDown
  simp only [star_div₀,star_mul,sqrtGauge_star]
  apply (div_eq_div_iff (sqrtGauge_ne T) (sqrtGauge_ne S)).mpr
  calc
    (star (exteriorUpMatrix k h S T)*sqrtGauge S)*sqrtGauge S =
        star (exteriorUpMatrix k h S T)*(sqrtGauge S*sqrtGauge S) := by ring
    _ = (sqrtGauge T*sqrtGauge T)*exteriorDownMatrix k h T S := hu
    _ = (sqrtGauge T*exteriorDownMatrix k h T S)*sqrtGauge T := by ring

theorem normalized_adjoint_matrix (k h : ℕ) :
    Matrix.conjTranspose (normalizedUp k h) = normalizedDown k h := by
  ext T S
  exact normalized_adjoint_entry k h S T

end FQHEResearch.ChargedB09
