import FQHEResearch.StaticD05Gaussian

/-! Product Gaussian moments at four labelled positions. -/

namespace FQHEResearch.StaticD05.Four
open MeasureTheory StaticD01 StaticD03.Plane MvPolynomial
noncomputable section

def atSample (u : Sample 4) : P 4 →+* ℂ := eval (fun i => sample (u i))

def kernel (f g : P 4) (u : Sample 4) := star (atSample u f) * atSample u g

def scalar (f g : P 4) := ∫ u, kernel f g u ∂sphere 4

abbrev Power := Fin 4 →₀ ℕ

theorem at_monomial (m : Power) (c : ℂ) (u : Sample 4) :
    atSample u (monomial m c) = c * ∏ i, sample (u i) ^ m i := by
  rw [atSample,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]

theorem kernel_factor (a b : Power) (c d : ℂ) (u : Sample 4) :
    kernel (monomial a c) (monomial b d) u = star c * d *
      ∏ i, (star (sample (u i)) ^ a i * sample (u i) ^ b i) := by
  simp only [kernel,at_monomial,star_mul',star_prod,star_pow,Finset.prod_mul_distrib]
  ring

theorem monomial_scalar (a b : Power) (c d : ℂ) :
    scalar (monomial a c) (monomial b d) =
      star c * d * (if a = b then ∏ i, ((b i).factorial : ℂ) else 0) := by
  letI : MeasureSpace StaticD01.Plane.Disk := ⟨StaticD01.Plane.μ⟩
  letI : IsFiniteMeasure (volume : Measure StaticD01.Plane.Disk) := StaticD01.Plane.finite
  let f := fun i (s : StaticD01.Plane.Disk) => star (sample s) ^ a i * sample s ^ b i
  have he : (∫ u, ∏ i, f i (u i) ∂sphere 4) = ∏ i, ∫ s, f i s ∂StaticD01.Plane.μ :=
    integral_fintype_prod_eq_prod (Fin 4) (E := fun _ => StaticD01.Plane.Disk) f
  unfold scalar
  simp_rw [kernel_factor]
  rw [integral_const_mul,he]
  simp only [f,sample_integral]
  split_ifs with h
  · subst a; simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (a : Fin 4 → ℕ) ≠ b from
      fun he' => h (DFunLike.coe_injective he'))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]

theorem kernel_measurable (f g : P 4) : Measurable (kernel f g) := by
  have hm (p : P 4) : Measurable (fun u => atSample u p) := by
    induction p using MvPolynomial.induction_on with
    | C => simp [atSample]
    | add _ _ a b => simp only [map_add]; exact a.add b
    | mul_X f k h =>
      simp only [map_mul]
      apply h.mul
      simp only [atSample,eval_X,sample,StaticD01.Plane.angle]
      fun_prop
  exact (continuous_star.measurable.comp (hm f)).mul (hm g)

theorem mono_square (a : Power) (c : ℂ) :
    Integrable (kernel (monomial a c) (monomial a c)) (sphere 4) := by
  by_cases h : c = 0
  · rw [h,map_zero,show kernel 0 0 = 0 by funext u; simp [kernel]]
    exact integrable_zero _ _ _
  apply of_not_not; intro h'
  have hz : scalar (monomial a c) (monomial a c) = 0 := integral_undef h'
  rw [monomial_scalar,if_pos rfl] at hz
  have hn (i : Fin 4) : ((a i).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (a i)).ne'
  exact mul_ne_zero (mul_ne_zero (by simpa using h) h)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hn i) hz

end
end FQHEResearch.StaticD05.Four
