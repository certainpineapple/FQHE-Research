import FQHEResearch.PairedH03Paint
import FQHEResearch.JainA02TargetClusterOrder

/-! Ideal products measure the number of internal edges independently
of the exterior of the chosen cluster. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {J : Ideal R}

omit [Fintype I] in
theorem prod_order (f : I → R) (d : I → ℕ) (h : ∀ i ∈ S, f i ∈ J ^ d i) :
    ∏ i ∈ S, f i ∈ J ^ (∑ i ∈ S, d i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (h _ (mem_insert_self _ _))
      (ih (fun l hl => h _ (mem_insert_of_mem hl)))

omit [Fintype I] in
theorem inside_order (f : I → R) (hs : S ⊆ U) (n : ℕ) (h : ∀ i ∈ S, f i ∈ J^n) :
    ∏ i ∈ U, f i ∈ J ^ (S.card*n) := by
  obtain ⟨Q,hQ⟩ := prod_dvd_prod_of_subset S U f hs
  rw [hQ]
  apply Ideal.mul_mem_right
  simpa using prod_order f (fun _ => n) h

theorem lower {m n : ℕ} (hm : m ≤ n) {f : R} (h : f ∈ J^n) : f ∈ J^m :=
  Ideal.pow_le_pow_right hm h

omit [Fintype I] in
theorem row_order {x : I → R} {i : I} (hs : S ⊆ U) (hx : ∀ j ∈ S, x i-x j ∈ J) :
    rowProd x U i ∈ J ^ S.card := by
  simpa [rowProd] using inside_order (fun j => x i-x j) hs 1
    (J:=J) (fun j hj => by rw [pow_one]; exact hx j hj)

open JainA02RelativeIdeal JainA02RelativeOrderExact JainA02TargetClusterOrder
variable {N : ℕ} {L : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem relative_power (L : Finset (Fin (N+1))) (o : Fin (N+1)) (n : ℕ) :
    relativeIdeal o L 1 ^ n ≤ relativeIdeal o L n := by
  induction n with
  | zero =>
    intro f _
    rw [relative_order_iff]
    exact order_any _ _
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro f hf g hg
    exact relative_mul _ _ _ _ _ _ (ih hf) hg

theorem gap_mem {i j : Fin (N+1)} (hi : i ∈ L) (hj : j ∈ L) :
    MvPolynomial.X i - MvPolynomial.X j ∈ relativeIdeal o L 1 := by
  have hd (l) (hl : l ∈ L) : diff o l ∈ relativeIdeal o L 1 := by
    apply Ideal.subset_span
    exact ⟨fun _ => ⟨l,hl⟩, by simp [relativeGenerator]⟩
  simpa [diff] using Ideal.sub_mem _ (hd _ hi) (hd _ hj)

end FQHEResearch.PairedH03.Graph
