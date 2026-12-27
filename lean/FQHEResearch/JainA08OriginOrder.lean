import FQHEResearch.JainA02RelativeOrderExact

/-! Paper I, §21. A product of relative differences has the required
degree at the origin. This implication does not use global rotation. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08OriginOrder
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeOrderExact

variable {N : ℕ} {S : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem diff_order (ho : o ∈ S) {i : Fin (N+1)} (hi : i ∈ S) :
    orderAtLeast S 1 (diff o i) := by
  have hn := order_mul S 0 1 (-1) (X o) (order_any _ _) (order_X S o ho)
  rw [zero_add,neg_one_mul] at hn
  rw [diff, sub_eq_add_neg]
  exact order_add _ _ _ _ (order_X S i hi) hn

theorem generator_order (ho : o ∈ S) {c : ℕ} (w : Fin c → {i // i ∈ S}) :
    orderAtLeast S c (relativeGenerator o S w) := by
  unfold relativeGenerator
  induction c with
  | zero => exact order_any _ _
  | succ c ih =>
    rw [Fin.prod_univ_succ]
    simpa only [Nat.add_comm 1 c] using order_mul S 1 c _ _
      (diff_order ho (w 0).prop) (ih (fun j => w j.succ))

theorem relative_to_origin (ho : o ∈ S) {c : ℕ} {f : P N}
    (hf : f ∈ relativeIdeal o S c) : orderAtLeast S c f := by
  unfold relativeIdeal at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    exact generator_order ho w
  | zero => exact order_zero _ _
  | add f g _ _ hF hG => exact order_add _ _ _ _ hF hG
  | smul r f _ hF =>
    change orderAtLeast S c (r*f)
    simpa only [zero_add] using order_mul S 0 c _ _ (order_any _ r) hF

end FQHEResearch.JainA08OriginOrder
