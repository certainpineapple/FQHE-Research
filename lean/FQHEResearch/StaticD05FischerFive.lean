import FQHEResearch.StaticD05Sector
import FQHEResearch.StaticD04Derivative

/-! Match the polar realization of the D.14 unit sphere with the
coefficient Hilbert space of D04, including the five-particle sector. -/

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD01 MeasureTheory MvPolynomial
open scoped StaticD04 InnerProductSpace
open StaticD04 (Index mass mass_pos inner_monomial)
noncomputable section

variable {n : ℕ}

def evaluate (u : Sample n) : P n →+* ℂ := eval (fun i => Four.sample (u i))
def product (f g : P n) (u : Sample n) := star (evaluate u f) * evaluate u g

theorem mono_product (a b : Index n) (c d : ℂ) :
    (∫ u, product (monomial a c) (monomial b d) u ∂sphere n) =
      ⟪monomial a c,monomial b d⟫_ℂ := by
  letI : MeasureSpace StaticD01.Plane.Disk := ⟨StaticD01.Plane.μ⟩
  letI : IsFiniteMeasure (volume : Measure StaticD01.Plane.Disk) := StaticD01.Plane.finite
  let f := fun i (s : StaticD01.Plane.Disk) => star (Four.sample s)^a i * Four.sample s^b i
  have he : (∫ u, ∏ i, f i (u i) ∂sphere n) = ∏ i, ∫ s, f i s ∂StaticD01.Plane.μ :=
    integral_fintype_prod_eq_prod (Fin n) (E := fun _ => StaticD01.Plane.Disk) f
  have hu (u : Sample n) : product (monomial a c) (monomial b d) u =
      star c * d * ∏ i, f i (u i) := by
    rw [product,evaluate,eval_monomial,eval_monomial,Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp)]
    simp only [star_mul',star_prod,star_pow,f,Finset.prod_mul_distrib]
    ring
  simp_rw [hu]
  rw [integral_const_mul,he,inner_monomial,coeff_monomial]
  simp only [f,Four.sample_integral]
  by_cases h : a = b
  · subst b
    simp [mass,mul_comm,mul_left_comm,mul_assoc]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (a : Fin n → ℕ) ≠ b from
    fun he' => h (DFunLike.coe_injective he'))
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),if_neg (Ne.symm h),mul_zero,mul_zero]

theorem product_measurable (f g : P n) : Measurable (product f g) := by
  have hm (p : P n) : Measurable (fun u => evaluate u p) := by
    induction p using MvPolynomial.induction_on with
    | C => simp [evaluate]
    | add _ _ a b => simp only [map_add]; exact a.add b
    | mul_X f k h =>
      simp only [map_mul]
      apply h.mul
      simp only [evaluate,eval_X,Four.sample,StaticD01.Plane.angle]
      fun_prop
  exact (continuous_star.measurable.comp (hm f)).mul (hm g)

theorem mono_integrable (a : Index n) (c : ℂ) :
    Integrable (product (monomial a c) (monomial a c)) (sphere n) := by
  by_cases h : c = 0
  · rw [h,map_zero,show product (0:P n) 0 = 0 by funext u; simp [product]]
    exact integrable_zero _ _ _
  apply of_not_not
  intro he
  have hz := (mono_product a a c c).symm.trans (integral_undef he)
  rw [inner_self_eq_zero] at hz
  have := congrArg (coeff a) hz
  simp [coeff_monomial,h] at this

end
end FQHEResearch.StaticD05.Sector
