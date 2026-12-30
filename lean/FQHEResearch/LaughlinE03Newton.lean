import FQHEResearch.LaughlinE03Hermite
import FQHEResearch.LaughlinE03High
import Mathlib.Order.Interval.Finset.Fin

/-! Newton polynomials for a list with each argument repeated twice. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Sum Finset

variable {n : ℕ}

theorem Full.mul {d e : ℕ} {U V : Polynomial R} (hu : Full d U) (hv : Full e V) :
    Full (d+e) (U*V) := by
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add hu.deg hv.deg),
    by rw [coeff_mul_add_eq_of_natDegree_le hu.deg hv.deg, hu.lead, hv.lead, one_mul]⟩

theorem linear_full (x : R) : Full 1 (X - C x) :=
  ⟨natDegree_sub_le _ _ |>.trans (max_le natDegree_X_le (by simp)), by simp⟩

def node (x : Fin n → R) (i : Fin n) := ∏ j ∈ Iio i, (X - C (x j))

theorem node_full (x : Fin n → R) (i : Fin n) : Full i.val (node x i) := by
  have ht (t : Finset (Fin n)) : Full t.card (∏ j ∈ t, (X - C (x j))) := by
    induction t using Finset.induction_on with
    | empty => simp; exact ⟨by simp,by simp⟩
    | @insert a t ha ih =>
      rw [card_insert_of_not_mem ha, prod_insert ha, add_comm]
      exact (linear_full _).mul ih
  simpa [node] using ht (Iio i)

theorem node_zero (x : Fin n → R) {i j : Fin n} (hj : j < i) :
    eval (x j) (node x i) = 0 := by
  rw [node, eval_prod]
  exact prod_eq_zero (mem_Iio.mpr hj) (by simp)

def newton (x : Fin n → R) : Pair n → Polynomial R
  | inl i => node x i * node x i * (X-C (x i))
  | inr i => node x i * node x i

theorem newton_full (x : Fin n → R) (i : Pair n) :
    Full (double n i).val (newton x i) := by
  rcases i with i|i
  · exact (node_full x i).square.mul (linear_full _)
  · exact (node_full x i).square

theorem newton_tri (x : Fin n → R) (i j : Pair n) (h : double n j < double n i) :
    frame x (newton x) i j = 0 := by
  rcases i with i|i <;> rcases j with j|j
  · change 2*j.val+1 < 2*i.val+1 at h
    change eval (x j) (derivative (node x i * node x i * (X-C (x i)))) = 0
    simp [derivative_mul, node_zero x (show j < i by omega)]
  · change 2*j.val < 2*i.val+1 at h
    change eval (x j) (node x i * node x i * (X-C (x i))) = 0
    rcases (show j ≤ i by omega).lt_or_eq with hj|rfl
    · simp [node_zero x hj]
    · simp
  · change 2*j.val+1 < 2*i.val at h
    change eval (x j) (derivative (node x i * node x i)) = 0
    simp [derivative_mul, node_zero x (show j < i by omega)]
  · change 2*j.val < 2*i.val at h
    change eval (x j) (node x i * node x i) = 0
    simp [node_zero x (show j < i by omega)]

theorem confluent_det (x : Fin n → R) :
    (confluent x).det = (∏ i, ∏ j ∈ Iio i, (x i - x j))^4 := by
  have he := congrArg Matrix.det (frame_eq x (newton x)
    (fun i => (newton_full x i).deg.trans_lt (double n i).isLt))
  rw [det_mul, coords_unit _ (fun i => (newton_full x i).deg)
    (fun i => (newton_full x i).lead), one_mul, det_order _ (newton_tri x)] at he
  rw [← he, Fintype.prod_sum_type, ← prod_mul_distrib, ← prod_pow]
  apply prod_congr rfl
  intro i _
  change eval (x i) (derivative (node x i * node x i * (X-C (x i)))) *
    eval (x i) (node x i * node x i) = _
  simp [derivative_mul, node, eval_prod]
  ring

end FQHEResearch.LaughlinE03