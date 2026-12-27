import FQHEResearch.JainA05LocalRelabel
import FQHEResearch.JainA05NestedAction
import FQHEResearch.JainA05DetectorSlots
import FQHEResearch.JainA05BodySum

/-! Paper I, §12. A subset of at most k labels meeting each of
the k triples consists of exactly one label from each. -/

open Equiv
namespace FQHEResearch.JainA05ProbeSelection
open JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalAction JainA05LocalRestriction JainA05LocalRelabel
open JainA05NestedAction JainA05BodySum JainA05ProbeExchange JainA05ProbeIdeal

variable {N u q : ℕ}

abbrev Selection (q : ℕ) := Fin (q+1) → Fin 3

def pick (e : Split N u (ambient q)) (a : Selection q) : Finset (Fin (N+1)) :=
  Finset.univ.image fun i => inIdx e (slot i (a i))

@[simp] theorem pick_mem (e : Split N u (ambient q)) (a : Selection q) (i : Fin (q+1)) :
    inIdx e (slot i (a i)) ∈ pick e a :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem pick_inj (e : Split N u (ambient q)) : Function.Injective (pick e) := by
  intro a b he
  funext i
  have h := pick_mem e a i
  rw [he,pick] at h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  obtain ⟨rfl,heq⟩ := slot_injective (inIdx_inj e hj)
  exact heq.symm

@[simp] theorem pick_card (e : Split N u (ambient q)) (a : Selection q) :
    (pick e a).card = q+1 := by
  rw [pick,Finset.card_image_of_injective]
  · simp
  · exact fun i j h => (slot_injective (inIdx_inj e h)).1

theorem pick_zero (e : Split N u (ambient q)) :
    pick e 0 = insideSet (combine e (split q)) := by
  rw [insideSet,combine_in,pick]
  apply congrArg (fun g => Finset.univ.image g)
  funext i
  rw [Function.comp_apply,(inside i).1,← (inside i).2]
  rfl

noncomputable def swaps (a : Selection q) : Choices q := fun i => Equiv.swap 0 (a i)

theorem pick_relabel (e : Split N u (ambient q)) (a : Selection q) :
    pick e a = insideSet (relabel (combine e (split q)) (liftPerm e (shuffle (swaps a)))) := by
  rw [inside_relabel,← pick_zero,pick,pick,Finset.image_image]
  apply congrArg (fun g => Finset.univ.image g)
  funext i
  simp [lift_in,swaps]

theorem not_pick (e : Split N u (ambient q)) {S : Finset (Fin (N+1))}
    (hs : S.card ≤ q+1) (hn : S ∉ Finset.univ.image (pick e)) :
    ∃ i : Fin (q+1), ∀ j ∈ triple i, inIdx e j ∉ S := by
  by_contra! hh
  have ht (i : Fin (q+1)) : ∃ j : Fin 3, inIdx e (slot i j) ∈ S := by
    obtain ⟨j,hj,hj'⟩ := hh i
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨l,hj'⟩
  choose a ha using ht
  have hsub : pick e a ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ha i
  exact hn (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,
    Finset.eq_of_subset_of_card_le hsub ((pick_card e a).symm ▸ hs)⟩)

end FQHEResearch.JainA05ProbeSelection
