import FQHEResearch.ChargedF06CandidateGrade
import FQHEResearch.JainA02TargetClusterOrder

/-! Count the actual internal difference factors of a renamed block.
This works for an arbitrary cluster in the ambient particle labels. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02RelativeOrderExact JainA02TargetClusterOrder
open JainA02PhysicalDelta JainA02DeltaRelativeMinimum JainA02Eq14Factors
open FQHEResearch.JainDifferencePrime

theorem relative_weaken {N a b : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (h : a ≤ b) {F : P N} (hf : F ∈ relativeIdeal o S b) :
    F ∈ relativeIdeal o S a := by
  rw [relative_order_iff] at hf ⊢
  exact fun d hd => h.trans (hf d hd)

theorem relative_diff {N : ℕ} (S : Finset (Fin (N+1))) (o i j : Fin (N+1))
    (hi : i ∈ S) (hj : j ∈ S) :
    difference (R:=ℂ) i j ∈ relativeIdeal o S 1 := by
  have hd (a : Fin (N+1)) (ha : a ∈ S) : diff o a ∈ relativeIdeal o S 1 := by
    apply Ideal.subset_span
    refine ⟨fun _ => ⟨a,ha⟩,?_⟩
    simp [relativeGenerator]
  have he := Ideal.sub_mem (relativeIdeal o S 1) (hd j hj) (hd i hi)
  simpa [diff,difference] using he

theorem relative_power {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    {F : P N} (hf : F ∈ relativeIdeal o S c) (d : ℕ) :
    F^d ∈ relativeIdeal o S (c*d) := by
  induction d with
  | zero =>
    rw [pow_zero,Nat.mul_zero,relative_order_iff]
    exact order_any _ _
  | succ d ih =>
    rw [pow_succ,Nat.mul_succ]
    exact relative_mul S o _ _ _ _ ih hf

theorem relative_product {N : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset (Fin (N+1))) (o : Fin (N+1)) (s : Finset ι)
    (F : ι → P N) (c : ι → ℕ)
    (hf : ∀ i ∈ s, F i ∈ relativeIdeal o S (c i)) :
    (∏ i ∈ s, F i) ∈ relativeIdeal o S (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,relative_order_iff]
    exact order_any _ _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact relative_mul S o _ _ _ _ (hf i (Finset.mem_insert_self ..))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem renamed_delta_order {N m : ℕ} (f : Fin (m+1) → Fin (N+1))
    (S : Finset (Fin (N+1))) (o : Fin (N+1)) (d : ℕ) :
    rename f (Delta m ^ d) ∈ relativeIdeal o S
      (((Finset.univ.filter fun i => f i ∈ S).card).choose 2*d) := by
  classical
  let T := Finset.univ.filter fun i => f i ∈ S
  let E := Finset.univ.filter fun e : Edge m => e.val.1 ∈ T ∧ e.val.2 ∈ T
  have hc : E.card = T.card.choose 2 := internal_edge_card T
  have hp (e : Edge m) :
      rename f (difference (R:=ℂ) e.val.1 e.val.2 ^ d) ∈
        relativeIdeal o S (if e ∈ E then d else 0) := by
    by_cases he : e ∈ E
    · rw [if_pos he]
      have h := (Finset.mem_filter.mp he).2
      have hi : f e.val.1 ∈ S := (Finset.mem_filter.mp h.1).2
      have hj : f e.val.2 ∈ S := (Finset.mem_filter.mp h.2).2
      rw [map_pow]
      have hh := relative_power S o (relative_diff S o _ _ hi hj) d
      simpa [difference] using hh
    · rw [if_neg he,relative_order_iff]
      exact order_any _ _
  have hh := relative_product S o Finset.univ
    (fun e : Edge m => rename f (difference (R:=ℂ) e.val.1 e.val.2 ^ d))
    (fun e => if e ∈ E then d else 0) (fun e _ => hp e)
  have hs : (∑ e : Edge m, if e ∈ E then d else 0) = T.card.choose 2*d := by
    rw [← Finset.sum_filter]
    simp [hc]
  rw [hs] at hh
  simpa only [Delta,← Finset.prod_pow,map_prod,T] using hh

end FQHEResearch.OrderJump
