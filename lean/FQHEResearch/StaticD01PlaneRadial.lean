import FQHEResearch.StaticD01Sphere
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Polar coordinates for D.2. Put |w|² = −c log t with c = (4L+1)/2.
The radial density is c t^(4L), permitting t^L on each orbital in a pair. -/

namespace FQHEResearch.StaticD01.Plane
open MeasureTheory LinearMap Polynomial
noncomputable section

abbrev Disk := Axis × Axis
abbrev FunctionSpace := C(Disk, ℂ)

def scale (L : ℕ) : ℝ := ((4*L+1 : ℕ) : ℝ) / 2

theorem scale_pos (L : ℕ) : 0 < scale L := by unfold scale; positivity

/-- Gaussian times the absolute radial Jacobian, in the variable |w|². -/
theorem gaussian_density (L : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-2 * (-scale L * Real.log t)) * (scale L / t) =
      scale L * t ^ (4*L) := by
  rw [show -2 * (-scale L * Real.log t) = ((4*L+1 : ℕ) : ℝ) * Real.log t by
        unfold scale; ring,
      Real.exp_nat_mul, Real.exp_log ht, pow_succ]
  field_simp
  ring

def angle (s : Disk) : ℂ := Complex.exp (((2 * Real.pi * s.2.val : ℝ) : ℂ) * Complex.I)

def center (L : ℕ) (s : Disk) : ℂ :=
  (Real.sqrt (-scale L * Real.log s.1.val) : ℂ) * angle s

def t : FunctionSpace := ⟨fun s => (s.1.val : ℂ), by fun_prop⟩

/-- The weighted coordinate extends continuously to the infinite endpoint. -/
def w (L : ℕ) : FunctionSpace :=
  ⟨fun s => (Real.sqrt (-scale L * s.1.val * (s.1.val * Real.log s.1.val)) : ℂ) *
    angle s, by
    have h : Continuous (fun s : Disk => s.1.val * Real.log s.1.val) :=
      Real.Continuous.mul_log (by fun_prop)
    unfold angle
    fun_prop⟩

theorem w_apply (L : ℕ) (s : Disk) : w L s = t s * center L s := by
  change (Real.sqrt (-scale L * s.1.val * (s.1.val * Real.log s.1.val)) : ℂ) *
    angle s = (s.1.val : ℂ) * _
  rw [show -scale L * s.1.val * (s.1.val * Real.log s.1.val) =
        s.1.val ^ 2 * (-scale L * Real.log s.1.val) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq s.1.prop.1, Complex.ofReal_mul, mul_assoc]
  rfl

def μ := uniform.prod uniform

instance finite : IsFiniteMeasure μ := by unfold μ; infer_instance

def radial : FunctionSpace →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap

theorem radial_norm (f : FunctionSpace) :
    ‖radial f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  have he : (@inner ℂ _ _ (radial f) (radial f)).re = ‖radial f‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← he, radial, ContinuousLinearMap.coe_coe, MeasureTheory.ContinuousMap.inner_toLp]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal, Complex.ofReal_re]

end
end FQHEResearch.StaticD01.Plane
