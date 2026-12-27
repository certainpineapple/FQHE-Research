import FQHEResearch.JainA05RankStabilityLowerRows

/-! Paper I, §11. The first common shift restores the factor
W^(ps) and clears all Laurent indices, including the top row. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowProducts

variable {n c d L : ℕ}

theorem shift_injective (j : ℕ) : Function.Injective (shift j) := by
  intro R S h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [shift, JainA05RowProducts.rightMul] at h₁ h₂
  have hx : (X:ℂ[X])^j ≠ 0 := pow_ne_zero _ X_ne_zero
  have hb := mul_right_cancel₀ hx h₂
  rw [hb] at h₁
  exact Prod.ext (mul_right_cancel₀ hx (add_right_cancel h₁)) hb

theorem shift_left (a j : ℕ) (R : Row) :
    shift j (leftMul (X^a) R) = leftMul (X^a) (shift j R) := by
  simp only [shift, JainA05RowProducts.rightMul,JainA05RowProducts.leftMul]
  apply Prod.ext <;> dsimp <;> ring

theorem left_d (j L : ℕ) (hL : 0 < L) :
    leftMul (X^L) (shiftedD 0 j) = shiftedD L (j+L) := by
  rw [shiftedD_zero,shiftedD_pos _ _ (by omega),pow_add,derivative_mul]
  have he : (X:ℂ[X])^j * derivative (X^L) = C (L:ℂ) * X^(j+L-1) := by
    rw [derivative_X_pow, mul_left_comm, ← pow_add, show j+(L-1)=j+L-1 by omega]
  rw [he]
  simp only [JainA05RowProducts.leftMul]
  apply Prod.ext <;> dsimp <;> ring

theorem first_shift (p b : ℕ) (hL : 0 < L) (hc : c = b+L) (i : Fin (2*n)) :
    leftMul (X^L) (shift b (base n p i)) = lowered n c p L 0 (embed n c i) := by
  by_cases he : i.val+1 < n
  · have hi : (embed n c i).val = i.val+c := by simp [embed,he]
    rw [base,clearedPair,if_pos he,shift_e,lowered,if_pos (by omega),Nat.sub_zero,hi,hc]
    simp [JainA05RowProducts.leftMul,pow_add]
    ring
  have hi : (embed n c i).val = i.val+2*c := by simp [embed,he]
  by_cases ht : i.val+1 = 2*n
  · rw [base,clearedPair,if_neg he,if_pos ht,lowered,if_neg (by omega),if_pos (by omega),
      Nat.sub_zero,topAt_pair _ _ _ _ (by omega)]
    have hw : topAmp n p - ((n+c:ℕ)-L : ℂ) = ((p*(2*n-1) : ℕ):ℂ) - b := by
      unfold topAmp
      rw [hc]
      push_cast
      ring
    have hd : (X:ℂ[X])^n * derivative (X^b) = C (b:ℂ) * X^(n-1+b) := by
      rw [derivative_X_pow]
      cases b with
      | zero => simp
      | succ b =>
        rw [Nat.add_sub_cancel, mul_left_comm,← pow_add,show n+b=n-1+(b+1) by omega]
    rw [hw, show n+c-1 = n-1+b+L by omega, show n+c=n+b+L by omega]
    simp only [shift,JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,neg_mul,hd,
      map_sub,pow_add]
    apply Prod.ext <;> dsimp <;> ring
  · rw [base,clearedPair,if_neg he,if_neg ht,shift_d,left_d _ L hL,lowered,
      if_neg (by omega),if_neg (by omega),Nat.sub_zero,
      show (embed n c i).val+1-(n+c)=i.val+1-n+b+L by omega]

theorem initial_lowered (p b : ℕ) (h : d < L) (hc : c = b+L) (i : Fin (2*n)) :
    shift b (adjusted L d (base n p i)) = lowered n c p L d (embed n c i) := by
  apply shift_injective d
  have hh : 0+d < rowWeight (embed n c i) := by rw [embed_weight]; omega
  have he := shift_lowered p L d (embed n c i) hh
  rw [Nat.zero_add] at he
  rw [he, shift_comp, Nat.add_comm b d, ← shift_comp]
  change shift b (rightMul (X^d) (adjusted L d (base n p i))) = _
  rw [right_adjusted h, shift_left]
  exact first_shift p b (by omega) hc i

end FQHEResearch.JainA05RankStability.Exterior
