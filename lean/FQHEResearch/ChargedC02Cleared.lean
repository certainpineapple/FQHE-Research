import FQHEResearch.ChargedC02Pole

/-! Specializing the actual two-column B01 formula. The first
coordinate is at a centre and the second is initially free. -/

open Polynomial
namespace FQHEResearch.ChargedC02
noncomputable section

abbrev Poly₂ := MvPolynomial (Fin 2) ℂ

variable {a p : ℕ} {κ w : ℂ} {W : ℂ[X]}

theorem eval_lift (x : Fin 2 → ℂ) (i : Fin 2) (f : ℂ[X]) :
    MvPolynomial.eval x (chargedLiftRow i f) = f.eval (x i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [chargedLiftRow_add,map_add,eval_add,hf,hg]
  | monomial k c => simp [chargedLiftRow,eval₂_monomial,eval_monomial]

theorem delta_two : (chargedVandermonde : Poly₂) = chargedDifference 0 1 := by
  rw [chargedVandermonde_two_heads 0]
  simp [chargedPairCross,chargedVandermonde]

def clear (p : ℕ) (κ : ℂ) (W : ℂ[X]) (r : Fin 2 → Label a) : Poly₂ :=
  chargedPowerClearedRowsApply κ (chargedPowerC p) W (C (rho p)*W.derivative)
    r (List.finRange 2) (chargedVandermonde ^ p)

theorem clear_eval (hp : 1 ≤ p) (κ : ℂ) (hw : W.eval w = 0) (y : ℂ) (r : Fin 2 → Label a) :
    MvPolynomial.eval ![w,y] (clear p κ W r) =
      (rho p * W.derivative.eval w * (y-w)^(p-1)) * bCov w (r 0) *
        (response p κ w W (chargedBasisF (r 1)) (chargedPowerBasisB (r 1))).eval y := by
  rw [clear,delta_two,show List.finRange 2 = [0,1] by rfl]
  simp only [chargedPowerClearedRowsApply,chargedPowerClearedRow,map_add,map_mul,map_sub,
    eval_lift,MvPolynomial.eval_C,Matrix.cons_val_zero,hw,zero_mul,zero_add]
  rw [chargedB01Partial_pow,chargedPartial_difference_right _ _ (by decide)]
  have hpow : (y-w)^p = (y-w)^(p-1)*(y-w) := by rw [← pow_succ,Nat.sub_add_cancel hp]
  simp only [chargedDifference,map_add,map_mul,map_pow,map_one,map_natCast,map_sub,
    MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,hpow,bCov,
    chargedPowerBasisB,response,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_natCast]
  ring

def twoSum (p : ℕ) (κ : ℂ) (W : ℂ[X]) (T : Tensor a 2) : Poly₂ :=
  ∑ r, MvPolynomial.C (T r) * clear p κ W r

theorem sum_eval (hp : 1 ≤ p) (κ : ℂ) (hw : W.eval w = 0) (T : Tensor a 2) (y : ℂ) :
    MvPolynomial.eval ![w,y] (twoSum p κ W T) =
      (rho p * W.derivative.eval w * (y-w)^(p-1)) *
        (response p κ w W (first T w) (numerator T w)).eval y := by
  rw [twoSum,map_sum,chargedPairSuffix_sum 0,Fintype.sum_unique,response_sum,eval_finset_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,outer,chargedContract,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (default : Fin 0 → Label a) = Fin.elim0 := Subsingleton.elim _ _
  rw [map_mul,MvPolynomial.eval_C,clear_eval hp κ hw,h]
  simp only [show (1:Fin 2) = (0:Fin 1).succ from rfl,Fin.cons_zero,Fin.cons_succ]
  ring

theorem response_zero (hp : 1 ≤ p) {S : Finset ℂ} (hw : w ∈ S)
    (T : Tensor a 2) (he : twoSum p κ (chargedCenterProduct S) T = 0) :
    response p κ w (chargedCenterProduct S) (first T w) (numerator T w) = 0 := by
  apply chargedPolynomial_zero_off_finite _ {w}
  intro y hy
  rw [Finset.mem_singleton] at hy
  have h := sum_eval hp κ (chargedCenterProduct_eval_eq_zero S w hw) T y
  rw [he,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero
    (mul_ne_zero (rho_ne p) (chargedCenterProduct_derivative_ne_zero S w hw))
    (pow_ne_zero _ (sub_ne_zero.mpr hy)))

end
end FQHEResearch.ChargedC02
