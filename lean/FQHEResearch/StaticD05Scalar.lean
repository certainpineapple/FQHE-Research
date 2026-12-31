import FQHEResearch.StaticD05Monomial

/-! Extend the product moments to the polynomial ring; integrability
is needed whenever a sum is split under the integral. -/

namespace FQHEResearch.StaticD05.Four
open MeasureTheory StaticD01 StaticD03.Plane MvPolynomial
noncomputable section

theorem kernel_add_left (f g h : P 4) :
    kernel (f+g) h = kernel f h + kernel g h := by
  funext u; simp [kernel,add_mul]

theorem kernel_add_right (f g h : P 4) :
    kernel f (g+h) = kernel f g + kernel f h := by
  funext u; simp [kernel,mul_add]

theorem kernel_norm (f g : P 4) (u : Sample 4) :
    ‖kernel f g u‖ = ‖atSample u f‖ * ‖atSample u g‖ := by simp [kernel]

theorem kernel_integrable (f g : P 4) : Integrable (kernel f g) (sphere 4) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [kernel_add_left]; exact hf.add hg
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | add f g hf hg => rw [kernel_add_right]; exact hf.add hg
    | monomial b d =>
      refine ((mono_square a c).norm.add (mono_square b d).norm).mono'
        (kernel_measurable _ _).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply,kernel_norm]
      nlinarith [sq_nonneg (‖atSample u (monomial a c)‖ - ‖atSample u (monomial b d)‖),
        sq_nonneg ‖atSample u (monomial a c)‖,sq_nonneg ‖atSample u (monomial b d)‖]

theorem scalar_add_left (f g h : P 4) : scalar (f+g) h = scalar f h + scalar g h := by
  unfold scalar
  rw [kernel_add_left]; simp only [Pi.add_apply]; rw [integral_add (kernel_integrable _ _) (kernel_integrable _ _)]

theorem scalar_add_right (f g h : P 4) : scalar f (g+h) = scalar f g + scalar f h := by
  unfold scalar
  rw [kernel_add_right]; simp only [Pi.add_apply]; rw [integral_add (kernel_integrable _ _) (kernel_integrable _ _)]

theorem scalar_const_left (c : ℂ) (f g : P 4) :
    scalar (C c*f) g = star c * scalar f g := by
  have h : kernel (C c*f) g = fun u => star c * kernel f g u := by
    funext u
    simp [kernel,atSample,mul_comm,mul_assoc,mul_left_comm]
  unfold scalar
  rw [h,integral_const_mul]

theorem scalar_const_right (c : ℂ) (f g : P 4) :
    scalar f (C c*g) = c * scalar f g := by
  have h : kernel f (C c*g) = fun u => c * kernel f g u := by
    funext u
    simp [kernel,atSample,mul_comm,mul_assoc,mul_left_comm]
  unfold scalar
  rw [h,integral_const_mul]

theorem scalar_symmetry (f g : P 4) : scalar f g = star (scalar g f) := by
  have h : kernel f g = fun u => star (kernel g f u) := by funext u; simp [kernel,mul_comm]
  unfold scalar
  rw [h]; simp only [Complex.star_def,integral_conj]

end
end FQHEResearch.StaticD05.Four
