import FQHEResearch.ChargedB09ExteriorSort
import FQHEResearch.ChargedB09K01Rotation

namespace FQHEResearch.ChargedB09
open Function

noncomputable def exteriorRowOp {k h : ℕ} (S : ExteriorRows k h) (i : Fin 8) : Operator :=
  (orbital (level k (exteriorPick S i).val) (orbit (exteriorPick S i).val)).op

noncomputable def exteriorSlater {k h : ℕ} (S : ExteriorRows k h) : Promotion.State 7 :=
  Promotion.slater (q:=7) (m:=3) 2 (exteriorRowOp S)

/-- A duplicate row in the true projected determinant is exactly zero,
with no assumption of injectivity of the projected row map. -/
theorem physicalSlater_duplicate_zero (W : Fin 8 → Operator) {i j : Fin 8}
    (hne : i ≠ j) (he : W i = W j) :
    Promotion.slater (q:=7) (m:=3) 2 W = 0 := by
  apply JainK01Tensor.coordinates_inj 7
  rw [slater_K01_coordinates,map_zero]
  exact JainK01Alternant.duplicate_zero _ _ hne (congrArg extendOp he)

theorem exteriorSlater_edge_lower {k h : ℕ} (S T : ExteriorRows k h)
    (a b : ShellRow k) (he : exteriorEdge S.val T.val a b)
    (i : Fin 8) (hi : exteriorPick S i = a) :
    Promotion.slater (q:=7) (m:=3) 2
      (update (exteriorRowOp S) i (orbital (level k a.val) (orbit a.val+1)).op) =
      exteriorSlater T := by
  have hsort := exteriorPick_adjacent S T a b he i hi
  obtain ⟨ha,hb,hab,h3,h9,hT⟩ := he
  have hl : level k b.val = level k a.val := by rw [hab,level_adjacent k h3 h9]
  have ho : orbit b.val = orbit a.val+1 := by rw [hab,orbit_adjacent h3 h9]
  unfold exteriorSlater
  congr 1
  funext j
  by_cases hj : j=i
  · subst j
    rw [update_self]
    unfold exteriorRowOp
    rw [hsort,update_self,hl,ho]
  · rw [update_of_ne hj]
    unfold exteriorRowOp
    rw [hsort,update_of_ne hj]

theorem exteriorSlater_edge_raise {k h : ℕ} (S T : ExteriorRows k h)
    (a b : ShellRow k) (he : exteriorEdge S.val T.val a b)
    (i : Fin 8) (hi : exteriorPick S i = a) :
    Promotion.slater (q:=7) (m:=3) 2
      (update (exteriorRowOp T) i (orbital (level k b.val) (orbit b.val-1)).op) =
      exteriorSlater S := by
  have hsort := exteriorPick_adjacent S T a b he i hi
  obtain ⟨ha,hb,hab,h3,h9,hT⟩ := he
  have hl : level k b.val = level k a.val := by rw [hab,level_adjacent k h3 h9]
  have ho : orbit b.val = orbit a.val+1 := by rw [hab,orbit_adjacent h3 h9]
  unfold exteriorSlater
  congr 1
  funext j
  by_cases hj : j=i
  · subst j
    rw [update_self]
    unfold exteriorRowOp
    rw [hi,hl,ho,show orbit a.val+1-1=orbit a.val by omega]
  · rw [update_of_ne hj]
    unfold exteriorRowOp
    rw [hsort,update_of_ne hj]

/-- Forbidden adjacent moves through an already occupied row give
duplicate physical rows, hence vanish in the actual Slater. -/
theorem exteriorSlater_lower_occupied_zero {k h : ℕ} (S : ExteriorRows k h)
    (a b : ShellRow k) (ha : a ∈ S.val) (hb : b ∈ S.val)
    (hab : b.val=a.val+1) (h3 : a.val ≠ 3) (h9 : a.val ≠ 9)
    (i : Fin 8) (hi : exteriorPick S i = a) :
    Promotion.slater (q:=7) (m:=3) 2
      (update (exteriorRowOp S) i (orbital (level k a.val) (orbit a.val+1)).op) = 0 := by
  have hmem : b ∈ Set.range (exteriorPick S) := by rw [exteriorPick_range]; exact hb
  obtain ⟨j,hj⟩ := hmem
  have hn : i ≠ j := by
    intro h
    subst j
    have h' := congrArg Fin.val (hi.symm.trans hj)
    omega
  apply physicalSlater_duplicate_zero _ hn
  rw [update_self,update_of_ne hn.symm]
  unfold exteriorRowOp
  rw [hj,hab,level_adjacent k h3 h9,orbit_adjacent h3 h9]

theorem exteriorSlater_raise_occupied_zero {k h : ℕ} (S : ExteriorRows k h)
    (a b : ShellRow k) (ha : a ∈ S.val) (hb : b ∈ S.val)
    (hab : b.val=a.val+1) (h3 : a.val ≠ 3) (h9 : a.val ≠ 9)
    (i : Fin 8) (hi : exteriorPick S i = b) :
    Promotion.slater (q:=7) (m:=3) 2
      (update (exteriorRowOp S) i (orbital (level k b.val) (orbit b.val-1)).op) = 0 := by
  have hmem : a ∈ Set.range (exteriorPick S) := by rw [exteriorPick_range]; exact ha
  obtain ⟨j,hj⟩ := hmem
  have hn : i ≠ j := by
    intro h
    subst j
    have h' := congrArg Fin.val (hi.symm.trans hj)
    omega
  apply physicalSlater_duplicate_zero _ hn
  rw [update_self,update_of_ne hn.symm]
  unfold exteriorRowOp
  rw [hj,hab,level_adjacent k h3 h9,orbit_adjacent h3 h9,
    show orbit a.val+1-1=orbit a.val by omega]

end FQHEResearch.ChargedB09
