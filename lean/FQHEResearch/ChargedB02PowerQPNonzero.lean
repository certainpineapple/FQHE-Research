import FQHEResearch.ChargedB02PowerQPProjection

namespace FQHEResearch.PowerQP
open MvPolynomial

private theorem tail_injective {k : ℕ} {z : Fin (k+1) → ℂ} (hz : Function.Injective z) :
    Function.Injective (Fin.tail z) := fun _ _ he=>Fin.succ_inj.mp (hz he)

private theorem grow {k : ℕ} {z : Fin (k+1) → ℂ} {W : Polynomial ℂ}
    (hz : Function.Injective z) (hW : ∀ i, W.eval (z i) ≠ 0) (m : ℕ) (i : Fin k) :
    (W*(Polynomial.X-Polynomial.C (z 0))^m).eval (Fin.tail z i) ≠ 0 := by
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact mul_ne_zero (hW i.succ) (pow_ne_zero _ (sub_ne_zero.mpr (fun h=>Fin.succ_ne_zero i (hz h))))

theorem trimerScalar_ne (s h : ℕ) (z : Fin h → ℂ) (hz : Function.Injective z)
    (W : Polynomial ℂ) (hW : ∀ i, W.eval (z i) ≠ 0) :
    trimerScalar s h z W ≠ 0 := by
  induction h generalizing W with
  | zero => exact one_ne_zero
  | succ h ih =>
    rw [trimerScalar]
    exact mul_ne_zero (mul_ne_zero (alpha_ne s) (pow_ne_zero _ (hW 0)))
      (ih (Fin.tail z) (tail_injective hz) _ (grow hz hW (3*s)))

theorem pairScalar_ne (s : ℕ) (hs : 1 ≤ s) (k : ℕ) (z : Fin (k+1) → ℂ)
    (hz : Function.Injective z) (W : Polynomial ℂ) (hW : ∀ i, W.eval (z i) ≠ 0) :
    pairScalar s k z W ≠ 0 := by
  have ha := chargedPowerPairScalar_ne s hs 1 one_ne_zero
  induction k generalizing W with
  | zero => exact mul_ne_zero ha (pow_ne_zero _ (hW 0))
  | succ k ih =>
    rw [pairScalar]
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ (hW 0)))
      (ih (Fin.tail z) (tail_injective hz) _ (grow hz hW (2*s)))

theorem trimerWeight_ne (s h : ℕ) (z : Fin h → ℂ) (v : ℂ) (hc : ∀ i,z i≠v)
    (W : Polynomial ℂ) (hW : W.eval v ≠ 0) :
    (trimerWeight s h z W).eval v ≠ 0 := by
  induction h generalizing W with
  | zero => exact hW
  | succ h ih =>
    rw [trimerWeight]
    apply ih _ (fun i=>hc i.succ)
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact mul_ne_zero hW (pow_ne_zero _ (sub_ne_zero.mpr (hc 0).symm))

end FQHEResearch.PowerQP
