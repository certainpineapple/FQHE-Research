import FQHEResearch.PairedH03Fixed

/-! Removing a forced row and summing an isolated row. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {i j : I} {x : I → R} {z : R}

theorem blue_empty (z : R) (x : I → R) (U B : Finset I) :
    blue z x U B ∅ = 1 := by
  have he : arrows ∅ U = {id} := by
    ext p
    rw [arrows_iff,mem_singleton]
    simp [admissible,funext_iff]
  simp [blue,he,blueTerm]

theorem blue_sum (z : R) (x : I → R) (U B : Finset I) (i : I) :
    blue z x U B (insert i D) =
      ∑ j ∈ U.erase i, ∑ p ∈ (arrows (insert i D) U).filter (fun p => p i = j),
        blueTerm z x U B (insert i D) p := by
  symm
  refine sum_fiberwise_of_maps_to (s:=arrows (insert i D) U) (t:=U.erase i)
    (g:=fun p : I → I => p i) ?_ (blueTerm z x U B (insert i D))
  intro p hp
  obtain ⟨h,h',_⟩ := (arrows_iff.mp hp).1 i (mem_insert_self _ _)
  exact mem_erase.mpr ⟨h',h⟩

theorem blue_fixed (z : R) (x : I → R) (B : Finset I) (hi : i ∉ D)
    (hj : j ∉ D) (hu : j ∈ U.erase i) :
    ∑ p ∈ (arrows (insert i D) U).filter (fun p => p i = j), blueTerm z x U B (insert i D) p =
      blueRow z x U B i j * blue z x U B D := by
  rw [fix_arrow hi hj (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm,blue,mul_sum]
  exact sum_congr rfl (fun p _ => update_term hi _ _ _ _ _ _)

theorem blue_force (z : R) (B : Finset I) (hi : i ∉ D)
    (hj : j ∉ D) (hu : j ∈ U.erase i) (he : x i = x j) :
    blue z x U B (insert i D) = blueRow z x U B i j * blue z x U B D := by
  rw [blue_sum _ _ _ _ i,sum_eq_single_of_mem j hu,blue_fixed z x B hi hj hu]
  intro k _ hk
  apply sum_eq_zero
  intro p hp
  exact blue_zero _ _ (mem_insert_self _ _) (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm he
    (by rw [(mem_filter.mp hp).2]; exact hk)

theorem blue_single (z : R) (x : I → R) (U B : Finset I) (i : I) :
    blue z x U B {i} = ∑ j ∈ U.erase i, blueRow z x U B i j := by
  change blue z x U B (insert i ∅) = _
  rw [blue_sum _ _ _ _ i]
  apply sum_congr rfl
  intro j hj
  rw [blue_fixed _ _ _ (by simp) (by simp) hj,blue_empty,mul_one]

end FQHEResearch.PairedH03.Graph
