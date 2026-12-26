import FQHEResearch.JainSphereRadial
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open MeasureTheory
open scoped Interval
namespace FQHEResearch.JainSphereAngular

noncomputable def angularMode (k : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp ((k : ℂ)*Complex.I*(φ : ℂ))

noncomputable def angularIntegral (k : ℤ) : ℂ :=
  ∫ φ : ℝ in (0 : ℝ)..(2*Real.pi), angularMode k φ

theorem angularMode_period (k : ℤ) : angularMode k (2*Real.pi)=1 := by
  have hbase : Complex.exp (((2*Real.pi : ℝ) : ℂ)*Complex.I)=1 := by
    have h : (((2*Real.pi : ℝ) : ℂ)*Complex.I)=
        (Real.pi : ℂ)*Complex.I+(Real.pi : ℂ)*Complex.I := by push_cast; ring
    rw [h,Complex.exp_add,Complex.exp_pi_mul_I]
    norm_num
  unfold angularMode
  have he : (k : ℂ)*Complex.I*((2*Real.pi : ℝ) : ℂ)=
      (k : ℂ)*(((2*Real.pi : ℝ) : ℂ)*Complex.I) := by ring
  rw [he,Complex.exp_int_mul,hbase,one_zpow]

/-- Exact angular Fourier orthogonality for the physical integer
spinor phase differences (no discretization and no orthogonality
assumption). -/
theorem angularIntegral_exact (k : ℤ) :
    angularIntegral k=if k=0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k=0
  · subst k
    simp [angularIntegral,angularMode,intervalIntegral.integral_const]
  · have hkC : (k : ℂ)≠0 := by exact_mod_cast hk
    have hz : (k : ℂ)*Complex.I≠0 := mul_ne_zero hkC Complex.I_ne_zero
    rw [if_neg hk]
    unfold angularIntegral angularMode
    rw [integral_exp_mul_complex hz]
    have hper := angularMode_period k
    unfold angularMode at hper
    rw [hper]
    simp

/-- The normalized angular integral kills every off-diagonal
single-particle overlap, even with an arbitrary radial prefactor. -/
theorem angular_radial_constant (k : ℤ) (r : ℂ) :
    (∫ φ : ℝ in (0 : ℝ)..(2*Real.pi), r*angularMode k φ) =
      if k=0 then r*((2*Real.pi : ℝ) : ℂ) else 0 := by
  rw [intervalIntegral.integral_const_mul]
  change r*angularIntegral k=_
  rw [angularIntegral_exact]
  split_ifs <;> simp

end FQHEResearch.JainSphereAngular
