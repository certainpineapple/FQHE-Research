import FQHEResearch.StaticD04Euler

/-! Fock ladder rules for arbitrary real directions. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped InnerProductSpace
noncomputable section

variable {s d : ℕ} {x : P s}

theorem inner_linear (v : Axis s) (x y : P s) :
    ⟪linear v * x,y⟫_ℂ = ⟪x,lower v y⟫_ℂ := by
  rw [linear, Finset.sum_mul, sum_inner, lower_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, C_mul', C_mul', inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_X]

theorem linear_grade (v : Axis s) : (linear v).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa only [zero_add] using (isHomogeneous_C (Fin s) (v i : ℂ)).mul (isHomogeneous_X ℂ i)

theorem lower_grade (v : Axis s) (hx : x.IsHomogeneous d) :
    (lower v x).IsHomogeneous (d-1) := by
  rw [lower_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa only [zero_add] using (isHomogeneous_C (Fin s) (v i : ℂ)).mul (derivative_grade hx i)

theorem lower_linear (v u : Axis s) : lower v (linear u) = C (dot v u : ℂ) := by
  have h (i) : pderiv i (linear u) = C (u i : ℂ) := by
    simp [linear,pderiv_C_mul,pderiv_X,Pi.single_apply]
  simp only [lower_apply,h,← map_mul,← map_sum, dot, Complex.ofReal_sum, Complex.ofReal_mul]

theorem lower_mul (v : Axis s) (x y : P s) :
    lower v (x*y) = lower v x * y + x * lower v y := by
  simp only [lower_apply,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem lower_pow (v : Axis s) (x : P s) (k : ℕ) :
    lower v (x^k) = C (k:ℂ) * x^(k-1) * lower v x := by
  simp only [lower_apply,pderiv_pow,map_natCast,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem commute_deriv (i j : Fin s) (x : P s) :
    pderiv i (pderiv j x) = pderiv j (pderiv i x) := by
  induction x using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ ih ih' => simp only [map_add,ih,ih']
  | mul_X g k ih =>
    have hz (a b : Fin s) : pderiv a (pderiv b (X k : P s)) = 0 := by
      by_cases h : k = b
      · simp [h]
      rw [pderiv_X_of_ne h,map_zero]
    simp only [pderiv_mul,map_add,hz,ih]
    ring

theorem lower_comm (v u : Axis s) (x : P s) : lower v (lower u x) = lower u (lower v x) := by
  simp only [lower_apply,map_sum,pderiv_C_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [commute_deriv j i, mul_left_comm]

theorem lower_sub (v u : Axis s) (c : ℝ) (x : P s) :
    lower (v - c • u) x = lower v x - (c:ℂ) • lower u x := by
  simp only [lower_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,← C_mul',
    Finset.mul_sum,mul_assoc]

end
end FQHEResearch.StaticD04
