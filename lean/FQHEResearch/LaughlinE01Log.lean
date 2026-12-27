import FQHEResearch.LaughlinE01Operator

/-! Clearing the denominators in the logarithmic derivative of Δ. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s : ℕ} {i j : Fin s}

local instance : NoZeroDivisors (P s) := finiteMvPolynomial_noZeroDivisors ℂ s

theorem delta_ne (s : ℕ) : Δ s ≠ 0 := by
  rw [Δ, chargedVandermonde_eq_det]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr X_injective

theorem pair_dvd (h : i ≠ j) : X i - X j ∣ Δ s := by
  have ha (a b : Fin s) (hab : a < b) : X b - X a ∣ Δ s := by
    let T := Finset.univ.filter (fun e : Fin s × Fin s => e.1 < e.2)
    have hm : (a,b) ∈ T := by simp [T,hab]
    let d := fun e : Fin s × Fin s => chargedDifference e.1 e.2
    refine ⟨∏ e ∈ T.erase (a,b), d e, ?_⟩
    exact (Finset.mul_prod_erase T d hm).symm
  rcases lt_or_gt_of_ne h with h|h
  · rw [← neg_sub, neg_dvd]; exact ha i j h
  · exact ha j i h

def omitted (i j : Fin s) : P s := if h : i ≠ j then (pair_dvd h).choose else 0

theorem omitted_eq (h : i ≠ j) : (X i - X j) * omitted i j = Δ s := by
  rw [omitted, dif_pos h, ← (pair_dvd h).choose_spec]

private theorem log_prod {α : Type} (S : Finset α) (f g : α → P s)
    (i : Fin s) (h : ∀ a ∈ S, pderiv i (f a) * Δ s = f a * g a) :
    pderiv i (∏ a ∈ S, f a) * Δ s = (∏ a ∈ S, f a) * ∑ a ∈ S, g a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pderiv_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pderiv_mul, add_mul,
      mul_assoc (f a), ih (fun b hb => h b (Finset.mem_insert_of_mem hb)),
      mul_right_comm _ _ (Δ s), h a (Finset.mem_insert_self _ _)]
    ring

private def edgeLog (i : Fin s) (e : Fin s × Fin s) :=
  (if i = e.1 then omitted i e.2 else 0) + (if i = e.2 then omitted i e.1 else 0)

private theorem edge_log_sum (i : Fin s) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin s × Fin s => e.1 < e.2), edgeLog i e =
      ∑ j ∈ others i, omitted i j := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hadd (p : Prop) [Decidable p] (x y : P s) :
      (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [edgeLog, hadd, ← ite_and]
  have he (a b : Fin s) (p : P s) :
      (if a < b ∧ i = a then p else 0) = (if i = a then if i < b then p else 0 else 0) := by
    by_cases h : i = a <;> simp [h]
  have hf (a b : Fin s) (p : P s) :
      (if a < b ∧ i = b then p else 0) = (if i = b then if a < i then p else 0 else 0) := by
    by_cases h : i = b <;> simp [h]
  simp only [he, hf, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if i = a then
    if i < b then omitted i b else 0 else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib, others, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [omitted, ne_eq, not_true_eq_false, dite_false, sub_zero]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

theorem derivative_delta (i : Fin s) :
    pderiv i (Δ s) = ∑ j ∈ others i, omitted i j := by
  apply mul_right_cancel₀ (delta_ne s)
  rw [mul_comm (∑ j ∈ others i, omitted i j) (Δ s), ← edge_log_sum]
  apply log_prod _ (fun e : Fin s × Fin s => chargedDifference e.1 e.2)
  rintro ⟨a,b⟩ hab
  have hn : a ≠ b := (show a < b from (Finset.mem_filter.mp hab).2).ne
  by_cases ha : i = a
  · subst i
    simp [edgeLog, chargedDifference, hn, hn.symm, Pi.single_apply]
    rw [← neg_sub (X a : P s) (X b), neg_mul, omitted_eq hn]
  by_cases hb : i = b
  · subst i
    simp [edgeLog, chargedDifference, hn, hn.symm, Pi.single_apply, omitted_eq hn.symm]
  simp [edgeLog, chargedDifference, ha, hb, Ne.symm ha, Ne.symm hb, Pi.single_apply]

end FQHEResearch.Laughlin
