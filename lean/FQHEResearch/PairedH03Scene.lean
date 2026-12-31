import FQHEResearch.PairedH03Compound

/-! At a test configuration there is one unshifted particle per center,
another at centers in K, and a displaced third particle at centers in L. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

def slots (u : I → Fin n × Bool) (a : Fin n) (b : Bool) :=
  univ.filter fun i => u i = (a,b)

def bit (K : Finset (Fin n)) (a : Fin n) : ℕ := if a ∈ K then 1 else 0

structure Scene (u : I → Fin n × Bool) (K L : Finset (Fin n)) : Prop where
  sub : L ⊆ K
  base : ∀ i, (slots u i false).card = 1 + bit K i
  extra : ∀ i, (slots u i true).card = bit L i

structure Fits (u : I → Fin n × Bool) (B : Finset I) (K L : Finset (Fin n)) : Prop
    extends Scene u K L where
  blueBase : ∀ i, (slots u i false ∩ B).card = bit K i
  blueExtra : ∀ i, (slots u i true ∩ B).card = bit L i

omit [DecidableEq I] in
@[simp] theorem mem_slots {a : Fin n} {b : Bool} {i : I} :
    i ∈ slots u a b ↔ u i = (a,b) := by simp [slots]

omit [DecidableEq I] in
theorem Scene.relabel {J : Type} [DecidableEq J] [Fintype J] (H : Scene u K L) (e : J ≃ I) :
    Scene (u ∘ e) K L := by
  have he (i b) : (slots (u ∘ e) i b).map e.toEmbedding = slots u i b := by
    ext x
    obtain ⟨l,rfl⟩ := e.surjective x
    simp [slots]
  constructor
  · exact H.sub
  · intro i; rw [← H.base,← he,card_map]
  · intro i; rw [← H.extra,← he,card_map]

theorem packet_slots (u : I → Fin n × Bool) (i : Fin n) :
    packet (Prod.fst ∘ u) i = slots u i false ∪ slots u i true := by
  ext x
  cases h : u x with
  | mk l b => cases b <;> simp [packet,h]

theorem disjoint_slots (u : I → Fin n × Bool) (i : Fin n) :
    Disjoint (slots u i false) (slots u i true) := by
  apply disjoint_left.mpr
  intro l hl hg
  simp only [mem_slots] at hl hg
  rw [hl] at hg
  simp at hg

theorem packet_blue (u : I → Fin n × Bool) (i : Fin n) (B : Finset I) :
    (packet (Prod.fst ∘ u) i ∩ B).card =
      (slots u i false ∩ B).card + (slots u i true ∩ B).card := by
  rw [packet_slots,union_inter_distrib_right,card_union_of_disjoint]
  exact (disjoint_slots u i).mono inter_subset_left inter_subset_left

theorem Scene.size (H : Scene u K L) (i : Fin n) :
    (packet (Prod.fst ∘ u) i).card = 1 + bit K i + bit L i := by
  rw [packet_slots,card_union_of_disjoint (disjoint_slots _ _),H.base,H.extra]

theorem Fits.redBase (H : Fits u B K L) (i : Fin n) : (slots u i false \ B).card = 1 := by
  have := card_inter_add_card_sdiff (slots u i false) B
  rw [H.blueBase,H.base] at this
  omega

theorem Fits.redExtra (H : Fits u B K L) (i : Fin n) : (slots u i true \ B).card = 0 := by
  have := card_inter_add_card_sdiff (slots u i true) B
  rw [H.blueExtra,H.extra] at this
  omega

end FQHEResearch.PairedH03.Graph
