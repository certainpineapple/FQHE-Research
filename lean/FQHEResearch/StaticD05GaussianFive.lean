import FQHEResearch.StaticD05FischerFive

/-! Gaussian isometry on the full polynomial space and the
normalization of the lowest-layer input, at arbitrary degree. -/

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD01 MeasureTheory MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {n : ℕ} {f g h : P n}

def Identified (f g : P n) :=
  Integrable (product f g) (sphere n) ∧ (∫ u, product f g u ∂sphere n) = ⟪f,g⟫_ℂ

theorem Identified.left (a : Identified f h) (b : Identified g h) : Identified (f+g) h := by
  have he : product (f+g) h = product f h + product g h := by
    funext u; simp [product,add_mul]
  refine ⟨he.symm ▸ a.1.add b.1,?_⟩
  simp only [he,Pi.add_apply,integral_add a.1 b.1,a.2,b.2,inner_add_left]

theorem Identified.right (a : Identified f g) (b : Identified f h) : Identified f (g+h) := by
  have he : product f (g+h) = product f g + product f h := by
    funext u; simp [product,mul_add]
  refine ⟨he.symm ▸ a.1.add b.1,?_⟩
  simp only [he,Pi.add_apply,integral_add a.1 b.1,a.2,b.2,inner_add_right]

theorem identified (f g : P n) : Identified f g := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ a b => exact a.left b
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | add _ _ a b => exact a.right b
    | monomial b d =>
      refine ⟨?_,mono_product _ _ _ _⟩
      refine ((mono_integrable a c).norm.add (mono_integrable b d).norm).mono'
        (product_measurable _ _).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply,product,norm_mul,norm_star]
      nlinarith [sq_nonneg (‖evaluate u (monomial a c)‖ - ‖evaluate u (monomial b d)‖),
        sq_nonneg ‖evaluate u (monomial a c)‖,sq_nonneg ‖evaluate u (monomial b d)‖]

theorem gaussian_norm (f : P n) : size f = ‖f‖^2 := by
  apply Complex.ofReal_injective
  have he (u : Sample n) : ((‖evaluate u f‖^2 : ℝ) : ℂ) = product f f u := by
    rw [product,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change ((∫ u, ‖evaluate u f‖^2 ∂sphere n : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [(identified f f).2,inner_self_eq_norm_sq_to_K]
  simp

theorem units_eq (n p M : ℕ) :
    units n p M = {f : P n | Relative n M f ∧ Physical p f ∧ ‖f‖ = 1} := by
  ext f
  simp only [units,Set.mem_setOf_eq,gaussian_norm]
  have h : ‖f‖^2 = 1 ↔ ‖f‖ = 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg f]
    · intro h; rw [h,one_pow]
  rw [h]

end
end FQHEResearch.StaticD05.Sector
