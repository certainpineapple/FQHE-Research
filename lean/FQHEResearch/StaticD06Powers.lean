import FQHEResearch.StaticD06Oscillator

/-! Removing all quanta of one oscillator from a Fischer product. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05.Four MvPolynomial
open scoped InnerProductSpace
noncomputable section

theorem pairing_zero (d : ℕ) (f : P 4) : pairing d f 0 = 0 := by
  rw [pairing,map_zero,inner_zero_right,zero_div]

theorem pairing_add (d : ℕ) (f g h : P 4) :
    pairing d f (g + h) = pairing d f g + pairing d f h := by
  rw [pairing,pairing,pairing,map_add,inner_add_right,add_div]

theorem pairing_vacuum (v : Axis) (f g : P 4) (d : ℕ) (hg : lower v g = 0) :
    pairing d (create v * f) g = 0 := by
  cases d with
  | zero =>
    have h : tensor 0 (create v * f) = 0 := by
      ext w
      change constantCoeff (create v * f) = (0:ℂ)
      simp only [create,map_mul,map_sum,constantCoeff_X,mul_zero,Finset.sum_const_zero,zero_mul]
    rw [pairing,h,inner_zero_left,zero_div]
  | succ d => rw [pairing_create,hg,pairing_zero]

def oscillatorWeight (l : I) (n : ℕ) : ℕ := n.factorial * lengthSq l ^ n

theorem pairing_powers (t l : I) (f g : P 4) (d n m : ℕ)
    (hf : lower (axisAt t l) f = 0) (hg : lower (axisAt t l) g = 0) :
    pairing (d+n) (create (axisAt t l)^n * f) (create (axisAt t l)^m * g) =
      if n = m then (oscillatorWeight l n : ℂ) * pairing d f g else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [oscillatorWeight]
    | succ m =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc,← pairing_swap,
        pairing_vacuum _ _ _ _ hf,star_zero,if_neg (Nat.succ_ne_zero m).symm]
  | succ n ih =>
    rw [pow_succ' _ n,mul_assoc]
    cases m with
    | zero =>
      rw [pow_zero,one_mul,pairing_vacuum _ _ _ _ hg,if_neg (Nat.succ_ne_zero n)]
    | succ m =>
      rw [← Nat.add_assoc,pairing_create,lower_mul,hg,mul_zero,add_zero,lower_power,
        lower_axis,if_pos rfl,Nat.add_sub_cancel]
      rw [mul_right_comm (C _) _ (C _),← map_mul,mul_assoc,pairing_mul,ih]
      simp only [Nat.succ.injEq]
      by_cases h : n = m
      · subst m
        simp only [if_true,oscillatorWeight,Nat.factorial_succ,pow_succ,Nat.cast_mul,
          Nat.cast_pow]
        ring
      · simp [h]

theorem pairing_unit : pairing 0 1 1 = 1 := by
  have h (w : Word 0) : tensor 0 1 w = (1:ℂ) := by
    change constantCoeff (1 : P 4) = (1:ℂ)
    exact map_one _
  simp [pairing,PiLp.inner_apply,h,Word]

end
end FQHEResearch.StaticD06
