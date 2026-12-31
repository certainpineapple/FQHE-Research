import FQHEResearch.PairedH03Paint

/-! Conditioning one arrow to point outside the active rows leaves
all remaining admissible choices independent of it. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {i j : I}

omit [Fintype I] in
theorem insert_arrow (hi : i ∉ D) (hj : j ∉ D) (hu : j ∈ U) (hne : i ≠ j)
    (hp : admissible D U p) : admissible (insert i D) U (Function.update p i j) := by
  constructor
  · intro l hl
    rcases mem_insert.mp hl with rfl|hg
    · simp [hu,hne.symm,hp.2 _ hj]
    have hl' : l ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hl']
    obtain ⟨ha,hb,hc⟩ := hp.1 _ hg
    refine ⟨ha,hb,?_⟩
    by_cases h : p l = i
    · rw [h,Function.update_self]
      exact fun he => hj (he.symm ▸ hg)
    rwa [Function.update_of_ne h]
  · intro l hl
    simp only [mem_insert,not_or] at hl
    rw [Function.update_of_ne hl.1,hp.2 _ hl.2]

theorem fix_arrow (hi : i ∉ D) (hj : j ∉ D) (hu : j ∈ U) (hne : i ≠ j)
    (F : (I → I) → R) :
    ∑ p ∈ (arrows (insert i D) U).filter (fun p => p i = j), F p =
      ∑ p ∈ arrows D U, F (Function.update p i j) := by
  apply sum_bij' (fun p _ => cut D p) (fun p _ => Function.update p i j)
  · intro p hp
    have h := arrows_iff.mp (mem_filter.mp hp).1
    exact arrows_iff.mpr (cut_mem h (subset_insert _ _)
      (fun _ hl => (h.1 _ (mem_insert_of_mem hl)).1))
  · exact fun p hp => mem_filter.mpr ⟨arrows_iff.mpr
      (insert_arrow hi hj hu hne (arrows_iff.mp hp)),Function.update_self _ _ _⟩
  · intro p hp
    have h := arrows_iff.mp (mem_filter.mp hp).1
    funext l
    by_cases hl : l = i
    · rw [hl,Function.update_self,(mem_filter.mp hp).2]
    rw [Function.update_of_ne hl,cut]
    split
    · rfl
    exact (h.2 l (by simp [hl, *])).symm
  · intro p hp
    funext l
    by_cases hl : l ∈ D
    · have hn : l ≠ i := by rintro rfl; contradiction
      simp [hl,cut,hn]
    simp only [cut,if_neg hl]
    exact ((arrows_iff.mp hp).2 l hl).symm
  · intro p hp
    have h := arrows_iff.mp (mem_filter.mp hp).1
    congr 1
    funext l
    by_cases hl : l = i
    · rw [hl,Function.update_self,(mem_filter.mp hp).2]
    rw [Function.update_of_ne hl,cut]
    split
    · rfl
    exact h.2 l (by simp [hl, *])

omit [Fintype I] in
theorem update_term (hi : i ∉ D) (j : I) (z : R) (x : I → R) (B U : Finset I) (p : I → I) :
    blueTerm z x U B (insert i D) (Function.update p i j) =
      blueRow z x U B i j * blueTerm z x U B D p := by
  rw [blueTerm,prod_insert hi,Function.update_self]
  congr 1
  apply prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (show l ≠ i by rintro rfl; contradiction)]

end FQHEResearch.PairedH03.Graph
