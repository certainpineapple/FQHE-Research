import FQHEResearch.JainA05RankStabilityRho

/-! Paper I, §11. Multiplying the input by a positive power sum
moves a single row. Multiplying by the cleared negative power
sum moves all rows except the selected one. -/

open Function Equiv Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02RelativeIdeal

variable {q : ℕ}

noncomputable def shift (j : ℕ) (R : Row) := JainA05RowProducts.rightMul (X^j) R

theorem detOn_W (R : Fin (q+1) → Row) (j : ℕ) (H : P q) :
    detOn R (W q^j * H) = detOn (shift j ∘ R) H := by
  rw [detOn_sum,detOn_sum]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  have hw : W q^j = ∏ i : Fin (q+1), chargedLiftRow i (X^j) := by
    simp [W, ← Finset.prod_pow, chargedLiftRow]
  rw [hw, ← sweep_right_family H (fun _ => X^j)]
  rfl

private theorem selected (a b : ℕ) (i : Fin (q+1)) (R : Fin (q+1) → Row)
    (H : P q) (σ : Perm (Fin (q+1))) :
    sweepRows ((∏ k, chargedLiftRow k (if k=i then X^a else X^b)) * H) (R ∘ σ) =
      sweepRows H (update (shift b ∘ R) (σ i) (shift a (R (σ i))) ∘ σ) := by
  rw [← sweep_right_family H (fun k => if k=i then X^a else X^b)]
  apply congrArg (sweepRows H)
  funext k
  by_cases he : k = i
  · subst k
    rw [Function.comp_apply, Function.comp_apply, update_self, if_pos rfl]
    rfl
  · rw [Function.comp_apply, Function.comp_apply, update_of_ne (σ.injective.ne he), if_neg he]
    rfl

theorem detOn_selected (a b : ℕ) (R : Fin (q+1) → Row) (H : P q) :
    detOn R ((∑ i, ∏ k : Fin (q+1), chargedLiftRow k (if k=i then X^a else X^b)) * H) =
    ∑ i, detOn (update (shift b ∘ R) i (shift a (R i))) H := by
  rw [← determinant_apply, Finset.sum_mul, map_sum]
  simp only [determinant_apply, detOn_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ => congrArg (parity σ • ·) (selected a b i R H σ)

theorem shift_zero (R : Row) : shift 0 R = R := by
  simp [shift,JainA05RowProducts.rightMul]

theorem detOn_positive (j : ℕ) (R : Fin (q+1) → Row) (H : P q) :
    detOn R ((∑ i, (MvPolynomial.X i : P q)^j) * H) =
      ∑ i, detOn (update R i (shift j (R i))) H := by
  have he (i : Fin (q+1)) :
      (∏ k, chargedLiftRow k (if k=i then X^j else X^0)) = (MvPolynomial.X i : P q)^j := by
    rw [Finset.prod_eq_single i]
    · simp [chargedLiftRow]
    · intro k _ hk
      simp [hk, chargedLiftRow]
    · simp
  have hs : shift 0 ∘ R = R := funext fun _ => shift_zero _
  simpa only [he,hs] using detOn_selected j 0 R H

theorem detOn_negative (j : ℕ) (R : Fin (q+1) → Row) (H : P q) :
    detOn R ((∑ i, (except MvPolynomial.X i : P q)^j) * H) =
      ∑ i, detOn (update (shift j ∘ R) i (R i)) H := by
  have he (i : Fin (q+1)) :
      (∏ k, chargedLiftRow k (if k=i then X^0 else X^j)) = (except MvPolynomial.X i : P q)^j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), except, ← Finset.prod_pow,
      if_pos rfl, pow_zero, show chargedLiftRow i 1 = 1 by simp [chargedLiftRow], one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [chargedLiftRow,(Finset.mem_erase.mp hk).1]
  simpa only [he,shift_zero] using detOn_selected 0 j R H

end FQHEResearch.JainA05RankStability.Exterior
