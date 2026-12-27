import FQHEResearch.JainA05RankStabilityPowerShift

/-! Paper I, §11. Exact right-translation of the ordinary row
families in the cleared and uncleared polynomial bases. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows

theorem shift_e (a j : ℕ) : shift j (X^a,0) = (X^(a+j),0) := by
  simp [shift,JainA05RowProducts.rightMul,pow_add]

theorem shiftedD_zero (a : ℕ) : shiftedD 0 a = (derivative (X^a),X^a) := by
  cases a <;> simp [shiftedD,derivative_X_pow]

theorem shift_d (a j : ℕ) : shift j (shiftedD 0 a) = shiftedD 0 (a+j) := by
  rw [shiftedD_zero, shiftedD_zero, pow_add, derivative_mul]
  rfl

theorem shiftedD_pos (L a : ℕ) (ha : 0 < a) :
    shiftedD L a = (derivative (X^a) - C (L:ℂ)*X^(a-1), X^a) := by
  rw [shiftedD, if_pos ha, derivative_X_pow, map_sub, sub_mul]

theorem shift_shiftedD (L a j : ℕ) (ha : 0 < a) :
    shift j (shiftedD L a) = shiftedD L (a+j) := by
  rw [shiftedD_pos L a ha, shiftedD_pos L (a+j) (by omega),
    show a+j-1=a-1+j by omega,pow_add,pow_add,derivative_mul]
  simp only [shift,JainA05RowProducts.rightMul]
  apply Prod.ext <;> dsimp
  ring

theorem shift_comp (i j : ℕ) (R : Row) : shift j (shift i R) = shift (i+j) R := by
  simp only [shift,JainA05RowProducts.rightMul,pow_add,derivative_mul]
  apply Prod.ext <;> dsimp <;> ring

theorem shift_add (j : ℕ) (R S : Row) : shift j (R+S) = shift j R + shift j S := by
  simp only [shift,JainA05RowProducts.rightMul,Prod.fst_add,Prod.snd_add]
  apply Prod.ext <;> dsimp <;> ring

theorem shift_smul (j : ℕ) (c : ℂ) (R : Row) : shift j (c • R) = c • shift j R := by
  simp only [shift,JainA05RowProducts.rightMul,Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul]
  apply Prod.ext <;> dsimp <;> simp only [smul_eq_C_mul] <;> ring

theorem shift_sub (j : ℕ) (R S : Row) : shift j (R-S) = shift j R - shift j S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ S, shift_add, shift_smul, neg_one_smul, sub_eq_add_neg]

theorem powerWord_snoc {I : Type*} [Fintype I] {A : Type*} [CommRing A] (B : I → A)
    (u : List ℕ+) (j : ℕ+) :
    powerWord B (u++[j]) = (∑ i, B i^j.val) * powerWord B u := by
  simp only [powerWord, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons,List.prod_nil, mul_one, one_mul, mul_comm]

theorem word_snoc {K : Type*} [LinearOrder K] [Fintype K] (R : ℕ+ → Matrix K K ℂ)
    (u : List ℕ+) (j : ℕ+) :
    word R (u++[j]) = word R u * rho (R j) := by
  simp [word]

theorem degreeWord_snoc (u : List ℕ+) (j : ℕ+) : degreeWord (u++[j]) = degreeWord u + j.val := by
  simp [degreeWord]

end FQHEResearch.JainA05RankStability.Exterior
