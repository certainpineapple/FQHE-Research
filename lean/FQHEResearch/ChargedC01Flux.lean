import FQHEResearch.ChargedC01Clearing
import FQHEResearch.ChargedB05Flux
import FQHEResearch.ChargedCenterDivision

/-! The left and right multipliers of a cleared row have degrees at
most |S| and r. This checks the boundary relation even in the top slot. -/

open Polynomial
namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA05RowProducts JainA02FluxBasis Exciton
open SingleQP hiding Row

variable {p D r m q : ℕ} {d : Row}

theorem insertion_bound (p : ℕ) (t u : Args r) (a : Option (Fin r)) :
    (insertions p t u a).natDegree ≤ r := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin r, 1 := by
      apply Finset.sum_le_sum
      intro j _
      split <;> simp only [natDegree_X_sub_C,natDegree_one,le_refl,zero_le]
    _ = r := by simp

theorem action_degree (hd : d ∈ chargedOriginalRowSpace m (D:ℂ)) (f : ℂ[X])
    (hf : f.natDegree ≤ D) : (action (lift d) f).natDegree ≤ D+m := by
  have hlin : action (lift d) f =
      ∑ i ∈ Finset.range (f.natDegree + 1), action (lift d) (C (f.coeff i) * X^i) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp only [action,chargedQPRowAction,lift,map_sum,Finset.mul_sum,Finset.sum_add_distrib]
  rw [hlin]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [action_Cmul]
  exact (natDegree_C_mul_le _ _).trans ((low_physical hd).valid i
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hf))

theorem compose_bound (hD : 1 ≤ D) (hr : r ≤ m)
    (hd : d ∈ chargedOriginalRowSpace (m-r) ((D+r:ℕ):ℂ))
    {a b : ℂ[X]} {s : ℕ} (ha : a.natDegree ≤ s) (hb : b.natDegree ≤ r) :
    leftMul a (rightMul b d) ∈ chargedOriginalRowSpace (m+s) (D:ℂ) := by
  apply low_bounds hD
  change Valid D (m+s) (lift _)
  intro k hk
  have he : action (lift (leftMul a (rightMul b d))) (X^k) =
      a * action (lift d) (b * X^k) := by
    simp only [action,chargedQPRowAction,lift,JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,derivative_mul,zero_mul]
    ring
  have hi := action_degree hd (b * X^k)
    ((natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)))
  rw [he]
  exact natDegree_mul_le.trans (by omega)

theorem cleared_mem (hp : 1 ≤ p*q) (hr : r ≤ m) (S : Finset ℂ) (t u : Args r)
    (a : Option (Fin r)) (hd : a = none →
      d ∈ chargedOriginalRowSpace (m-r) ((p*q+r:ℕ):ℂ)) :
    cleared p S t u a d ∈ Shell p (m+S.card) q := by
  classical
  apply compose_bound hp hr _ _ (insertion_bound p t u a)
  · cases a with
    | none => exact hd rfl
    | some i =>
      have he : plain d (some i) u = (1,C (u i)) := by
        simp [plain,Algebra.smul_def,Polynomial.algebraMap_eq]
      rw [he]
      refine ⟨?_,?_,?_⟩
      · intro j hj
        rw [coeff_one,if_neg (by omega)]
      · intro j hj
        rw [coeff_C,if_neg (by omega)]
      · rw [coeff_one,if_neg (by omega),coeff_C,if_neg (by omega),mul_zero]
  · rw [chargedCenterProduct_natDegree]
    cases a with
    | none => exact le_rfl
    | some i => exact Finset.card_erase_le

end FQHEResearch.ChargedC01
