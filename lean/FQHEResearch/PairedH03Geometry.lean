import FQHEResearch.PairedH03Fit

/-! The unshifted and displaced blue labels, and the unique red label
at each center. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

def ground (u : I → Fin n × Bool) (B : Finset I) := B.filter fun i => (u i).2 = false
def moved (u : I → Fin n × Bool) (B : Finset I) := B \ ground u B
def owner (u : I → Fin n × Bool) := Prod.fst ∘ u

omit [DecidableEq I] [Fintype I] in
@[simp] theorem mem_ground {i : I} :
    i ∈ ground u B ↔ i ∈ B ∧ (u i).2 = false := mem_filter

@[simp] theorem mem_moved {i : I} :
    i ∈ moved u B ↔ i ∈ B ∧ (u i).2 = true := by
  by_cases hb : i ∈ B <;> simp [moved,hb]

theorem Fits.red (H : Fits u B K L) {i : I} (hi : i ∉ B) : (u i).2 = false := by
  by_contra! hn
  have he : i ∈ slots u (u i).1 true \ B :=
    mem_sdiff.mpr ⟨mem_slots.mpr (Prod.ext rfl (by simpa using hn)),hi⟩
  rw [card_eq_zero.mp (H.redExtra _)] at he
  simp at he

theorem Fits.red_inj (H : Fits u B K L) {i j : I} (hi : i ∉ B) (hj : j ∉ B)
    (he : (u i).1 = (u j).1) : i = j := by
  refine card_le_one.mp (H.redBase (u j).1).le i ?_ j ?_
  · exact mem_sdiff.mpr ⟨mem_slots.mpr (Prod.ext he (H.red hi)),hi⟩
  exact mem_sdiff.mpr ⟨mem_slots.mpr (Prod.ext rfl (H.red hj)),hj⟩

theorem Fits.blue_inj (H : Fits u B K L) {i j : I} (hi : i ∈ B) (hj : j ∈ B)
    (he : u i = u j) : i = j := by
  have h (a b) : (slots u a b ∩ B).card ≤ 1 := by
    cases b
    · rw [H.blueBase]; unfold bit; split <;> decide
    rw [H.blueExtra]; unfold bit; split <;> decide
  exact card_le_one.mp (h (u j).1 (u j).2) i (mem_inter.mpr ⟨mem_slots.mpr he,hi⟩)
    j (mem_inter.mpr ⟨mem_slots.mpr rfl,hj⟩)

theorem Fits.ground_center (H : Fits u B K L) {i : I} (hi : i ∈ ground u B) :
    (u i).1 ∈ K := by
  obtain ⟨hb,hf⟩ := mem_ground.mp hi
  have h : 0 < (slots u (u i).1 false ∩ B).card := card_pos.mpr
    ⟨i,mem_inter.mpr ⟨mem_slots.mpr (Prod.ext rfl hf),hb⟩⟩
  by_contra hn
  simp [H.blueBase,bit,hn] at h

theorem Fits.moved_center (H : Fits u B K L) {i : I} (hi : i ∈ moved u B) :
    (u i).1 ∈ L := by
  obtain ⟨hb,hf⟩ := mem_moved.mp hi
  have h : 0 < (slots u (u i).1 true ∩ B).card := card_pos.mpr
    ⟨i,mem_inter.mpr ⟨mem_slots.mpr (Prod.ext rfl hf),hb⟩⟩
  by_contra hn
  simp [H.blueExtra,bit,hn] at h

theorem Fits.red_exists (H : Fits u B K L) (a : Fin n) :
    ∃ j, j ∉ B ∧ u j = (a,false) := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (slots u a false \ B).card by rw [H.redBase]; decide)
  exact ⟨j,(mem_sdiff.mp hj).2,mem_slots.mp (mem_sdiff.mp hj).1⟩

theorem Fits.blue_exists (H : Fits u B K L) {a : Fin n} (ha : a ∈ K) :
    ∃ j, j ∈ B ∧ u j = (a,false) := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (slots u a false ∩ B).card by
    rw [H.blueBase,bit,if_pos ha]; decide)
  exact ⟨j,(mem_inter.mp hj).2,mem_slots.mp (mem_inter.mp hj).1⟩

end FQHEResearch.PairedH03.Graph
