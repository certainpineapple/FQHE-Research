import FQHEResearch.PairedH03Ideal

/-! Orders of the directed monomials. A blue arrow pointing out of
the cluster raises the lower bound strictly. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {J : Ideal R} {x : I → R}

def together (J : Ideal R) (x : I → R) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, x i-x j ∈ J

def cost (r g : ℕ) := (r-g)*(r-g-1) + g*(r-2)

def inside (S D : Finset I) (p : I → I) :=
  ∑ i ∈ D, ((S.erase i).erase (p i)).card

omit [Fintype I] in
theorem red_order (hs : S ⊆ U) (h : together J x S) :
    red x (U \ B) ∈ J ^ ((S \ B).card*((S \ B).card-1)) := by
  apply inside_order _ (sdiff_subset_sdiff hs (Subset.refl _))
  intro i hi
  rw [← card_erase_of_mem hi]
  exact row_order (erase_subset_erase _ (sdiff_subset_sdiff hs (Subset.refl _)))
    (fun j hj => h _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp (mem_erase.mp hj).2).1)

omit [Fintype I] in
theorem blue_order (z : R) (hs : S ⊆ U) (hd : D ⊆ B) (hd' : D ⊆ S)
    (h : together J x S) :
    blueTerm z x U B B p ∈ J ^ inside S D p := by
  obtain ⟨Q,hQ⟩ := prod_dvd_prod_of_subset D B (fun i => blueRow z x U B i (p i)) hd
  rw [blueTerm,hQ]
  apply Ideal.mul_mem_right
  apply prod_order
  intro i hi
  apply Ideal.mul_mem_left
  exact row_order (erase_subset_erase _ (erase_subset_erase _ hs))
    (fun j hj => h _ (hd' hi) _ (mem_erase.mp (mem_erase.mp hj).2).2)

omit [Fintype I] in
theorem arrow_count (hs : D ⊆ S) (i : I) (hi : i ∈ D) :
    S.card - 2 ≤ ((S.erase i).erase (p i)).card := by
  by_cases h : p i ∈ S.erase i
  · rw [card_erase_of_mem h,card_erase_of_mem (hs hi)]; omega
  rw [erase_eq_of_not_mem h,card_erase_of_mem (hs hi)]; omega

omit [Fintype I] in
theorem internal_order (z : R) (hs : S ⊆ U) (h : together J x S) :
    monomial z x U B p ∈ J ^ ((S \ B).card*((S \ B).card-1) + inside S (S ∩ B) p) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul (red_order hs h) (blue_order _ hs inter_subset_right inter_subset_left h)

omit [Fintype I] in
theorem cost_le (S B : Finset I) (p : I → I) :
    cost S.card (S ∩ B).card ≤ (S \ B).card*((S \ B).card-1) + inside S (S ∩ B) p := by
  have he : S.card - (S ∩ B).card = (S \ B).card := by
    have := card_inter_add_card_sdiff S B
    omega
  rw [cost,he]
  apply Nat.add_le_add_left
  simpa using sum_le_sum (s:=S ∩ B) (arrow_count (p:=p) inter_subset_left)

theorem paint_order (z : R) (hs : S ⊆ U) (h : together J x S) :
    paint z x U B ∈ J ^ cost S.card (S ∩ B).card := by
  rw [paint_eq]
  exact Submodule.sum_mem _ fun p _ => lower (cost_le _ _ _) (internal_order z hs h)

end FQHEResearch.PairedH03.Graph
