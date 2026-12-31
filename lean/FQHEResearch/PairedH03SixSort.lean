import FQHEResearch.PairedH03SixRows

/-! Relabeling the two pairs and the two remaining singleton positions. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {e : Fin 6 ↪ I} {f : I → R} {w v x y : R}

omit [Fintype I] in
theorem six_map (e : Fin 6 ↪ I) : six e = univ.map e := by
  ext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    have he := mem_map_of_mem e (mem_univ j)
    exact iff_of_true (by fin_cases j <;> simp [six]) he
  simp [six,show ∀ j, i ≠ e j from fun _ hg => h ⟨_,hg.symm⟩,show ∀ j, e j ≠ i from fun _ hg => h ⟨_,hg⟩]

omit [Fintype I] in
theorem six_card (e : Fin 6 ↪ I) : (six e).card = 6 := by simp [six_map]

def reorder (e : Fin 6 ↪ I) (i j : Fin 6) := (Equiv.swap i j).toEmbedding.trans e

omit [Fintype I] in
theorem six_reorder (e : Fin 6 ↪ I) (i j : Fin 6) : six (reorder e i j) = six e := by
  rw [six_map,six_map,reorder,← map_map]
  simp

omit [Fintype I] [DecidableEq I] [CommRing R] in
theorem Reads.one (h : Reads e f w v x y) : Reads (reorder e 0 1) f w v x y := by
  intro l
  change f (e (Equiv.swap 0 1 l)) = _
  rw [h]
  fin_cases l <;> simp [Equiv.swap_apply_def]

omit [Fintype I] [DecidableEq I] [CommRing R] in
theorem Reads.two (h : Reads e f w v x y) : Reads (reorder e 2 3) f w v x y := by
  intro l
  change f (e (Equiv.swap 2 3 l)) = _
  rw [h]
  fin_cases l <;> simp [Equiv.swap_apply_def]

omit [Fintype I] [DecidableEq I] [CommRing R] in
theorem Reads.last (h : Reads e f w v x y) : Reads (reorder e 4 5) f w v y x := by
  intro l
  change f (e (Equiv.swap 4 5 l)) = _
  rw [h]
  fin_cases l <;> simp [Equiv.swap_apply_def]

theorem same_color (z : R) {i j : Fin 6} (hne : i ≠ j) (hB : B ⊆ six e)
    (hc : e i ∈ B ↔ e j ∈ B) (he : f (e i) = f (e j)) :
    paint z f (six e) B = 0 := by
  by_cases hi : e i ∈ B
  · exact both_blue z hB hi (hc.mp hi) (e.injective.ne hne) he
  have hi' : e i ∈ six e \ B := by simp [six_map,hi]
  have hj' : e j ∈ six e \ B := by simp [six_map,← hc,hi]
  rw [paint,red_zero hi' hj' (e.injective.ne hne) he,zero_mul]

omit [Fintype I] in
theorem classify (hB : B ⊆ six e) (hc : 3 ≤ B.card)
    (ha : e 0 ∉ B) (hb : e 1 ∈ B) (hd : e 2 ∉ B) (hg : e 3 ∈ B) :
    B = three e ∨ B = four e ∨ B = three (reorder e 4 5) := by
  have hs : B ⊆ four e := by
    intro i hi
    have := hB hi
    simp only [six,mem_insert,mem_singleton] at this
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | simp [four]
  by_cases h4 : e 4 ∈ B
  · by_cases h5 : e 5 ∈ B
    · exact Or.inr (Or.inl (Subset.antisymm hs (by simp [four,insert_subset_iff,hb,hg,h4,h5])))
    right; right
    have he : three (reorder e 4 5) = {e 1,e 3,e 4} := by
      simp [three,reorder,Equiv.swap_apply_def]
    rw [he]
    exact Subset.antisymm (fun i hi => by
      have := hs hi; simp [four] at this
      rcases this with rfl|rfl|rfl|rfl <;> first | contradiction | simp) (by simp [insert_subset_iff,hb,hg,h4])
  have hk : B ⊆ three e := by
    intro i hi
    have := hs hi; simp [four] at this
    rcases this with rfl|rfl|rfl|rfl <;> first | contradiction | simp [three]
  left
  exact eq_of_subset_of_card_le hk (by simpa [three,e.injective.eq_iff] using hc)

end FQHEResearch.PairedH03.Graph
