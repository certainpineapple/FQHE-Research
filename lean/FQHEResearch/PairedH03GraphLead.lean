import FQHEResearch.PairedH03Internal
import FQHEResearch.PairedH03Outside

/-! The lowest cluster term is a local graph polynomial times a
spectator polynomial. Arrows leaving the cluster cost an extra order. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {J : Ideal R} {x : I → R}

omit [Fintype I] in
theorem exits (z : R) (hs : S ⊆ U) (h : together J x S) (hc : 2 ≤ S.card)
    (hp : ¬ ∀ i ∈ S ∩ B, p i ∈ S) :
    monomial z x U B p ∈ J ^ (cost S.card (S ∩ B).card + 1) := by
  apply lower _ (internal_order z hs h)
  have he : S.card - (S ∩ B).card = (S \ B).card := by
    have := card_inter_add_card_sdiff S B
    omega
  have hl : (S ∩ B).card*(S.card-2) < inside S (S ∩ B) p := by
    have hu : (S ∩ B).card*(S.card-2) = ∑ _ ∈ S ∩ B, (S.card-2) := by simp
    rw [hu,inside]
    apply sum_lt_sum (arrow_count inter_subset_left)
    push_neg at hp
    obtain ⟨i,hi,hn⟩ := hp
    refine ⟨i,hi,?_⟩
    rw [erase_eq_of_not_mem (mt (mem_of_mem_erase) hn),card_erase_of_mem (mem_inter.mp hi).1]
    omega
  rw [cost,he]
  omega

theorem leading (z : R) (hs : S ⊆ U) (h : together J x S) (hc : 2 ≤ S.card) (B : Finset I) :
    ∃ Q, paint z x U B - paint z x S (S ∩ B)*Q ∈ J ^ (cost S.card (S ∩ B).card + 1) := by
  obtain ⟨Q,hQ⟩ := outside z x hs B
  have hu : S ∩ B ∪ (B \ S) = B := by ext; simp; tauto
  rw [closed,hu] at hQ
  refine ⟨Q,?_⟩
  rw [paint_eq,← hQ,← sum_filter_add_sum_filter_not (arrows B U) (fun p => ∀ i ∈ S ∩ B, p i ∈ S),
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun p hp => exits z hs h hc (mem_filter.mp hp).2

end FQHEResearch.PairedH03.Graph
