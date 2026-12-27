import FQHEResearch.JainA05RankStabilityCross

/-! Paper I, §11. Simultaneous multiplication on each side
of each differential row, including spectator slots. -/

open Polynomial Function
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02RelativeIdeal

variable {N : ℕ}

private theorem sweep_updates (H : P N) (f : Fin (N+1) → ℂ[X])
    (R : Fin (N+1) → Row) (S : Finset (Fin (N+1))) :
    let R' := fun i => if i ∈ S then rightMul (f i) (R i) else R i
    sweepRows H R' = sweepRows ((∏ i ∈ S, chargedLiftRow i (f i)) * H) R := by
  induction S using Finset.induction_on generalizing H with
  | empty => simp
  | @insert i S hi ih =>
    let A := fun j => if j ∈ S then rightMul (f j) (R j) else R j
    have he : (fun j => if j ∈ insert i S then rightMul (f j) (R j) else R j) =
        update A i (rightMul (f i) (A i)) := by
      funext j
      by_cases h : j=i
      · subst j
        simp [A,hi]
      · simp [A,h]
    dsimp only
    rw [he, sweep_right]
    change sweepRows _ (fun j => if j ∈ S then rightMul (f j) (R j) else R j) = _
    rw [ih, Finset.prod_insert hi, mul_assoc, mul_left_comm]

theorem sweep_right_family (H : P N) (f : Fin (N+1) → ℂ[X]) (R : Fin (N+1) → Row) :
    sweepRows H (fun i => rightMul (f i) (R i)) =
      sweepRows ((∏ i, chargedLiftRow i (f i)) * H) R := by
  simpa using sweep_updates H f R Finset.univ

private theorem sweep_outputs (H : P N) (f : Fin (N+1) → ℂ[X])
    (R : Fin (N+1) → Row) (S : Finset (Fin (N+1))) :
    let R' := fun i => if i ∈ S then leftMul (f i) (R i) else R i
    sweepRows H R' = (∏ i ∈ S, chargedLiftRow i (f i)) * sweepRows H R := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let A := fun j => if j ∈ S then leftMul (f j) (R j) else R j
    have he : (fun j => if j ∈ insert i S then leftMul (f j) (R j) else R j) =
        update A i (leftMul (f i) (A i)) := by
      funext j
      by_cases h : j=i
      · subst j
        simp [A,hi]
      · simp [A,h]
    dsimp only
    rw [he, sweep_left]
    unfold A
    rw [ih, Finset.prod_insert hi, mul_assoc]

theorem sweep_left_family (H : P N) (f : Fin (N+1) → ℂ[X]) (R : Fin (N+1) → Row) :
    sweepRows H (fun i => leftMul (f i) (R i)) =
      (∏ i, chargedLiftRow i (f i)) * sweepRows H R := by
  simpa using sweep_outputs H f R Finset.univ

/-- The polynomial row satisfying A' M_{X^d} = M_{X^L} A for
L>d. One extra power suffices even in the derivative term. -/
noncomputable def adjusted (L d : ℕ) (R : Row) : Row :=
  (X^(L-d)*R.1 - C (d:ℂ)*X^(L-d-1)*R.2, X^(L-d)*R.2)

theorem right_adjusted {L d : ℕ} (h : d < L) (R : Row) :
    rightMul (X^d) (adjusted L d R) = leftMul (X^L) R := by
  have hd : X^(L-d) * derivative (X^d : ℂ[X]) = C (d:ℂ)*X^(L-d-1)*X^d := by
    rw [derivative_X_pow]
    cases d with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, mul_assoc, mul_left_comm, ← pow_add, ← pow_add,
        show L-(k+1)+k = L-(k+1)-1+(k+1) by omega]
  have he : (X : ℂ[X])^(L-d)*X^d = X^L := by rw [← pow_add, Nat.sub_add_cancel h.le]
  simp only [JainA05RowProducts.rightMul, adjusted, JainA05RowProducts.leftMul]
  have hx := congrArg (fun p : ℂ[X] => p * R.2) hd
  apply Prod.ext <;> dsimp
  · rw [← he]
    linear_combination hx
  · rw [← he]
    ring

end FQHEResearch.JainA05RankStability.Exterior
