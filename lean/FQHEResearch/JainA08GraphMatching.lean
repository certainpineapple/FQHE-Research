import FQHEResearch.JainA08GraphPolynomial

/-! Pairing test. A nonzero product forces repeated arguments to use zero
edges, and each such edge uses the unique anchor of its slot. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

variable {h r : ℕ} {R : Type*} [CommRing R]

abbrev coreA (s : Slot h r) : Vertex h r := .inl (.inl s)
abbrev coreB (s : Slot h r) : Vertex h r := .inr (.inl s)
abbrev extraA (i : Fin h) : Vertex h r := .inl (.inr i)
abbrev extraB (i : Fin h) : Vertex h r := .inr (.inr i)

def anchor : Slot h r → Vertex h r
  | .inr (.inl i) => coreB (small i)
  | s => coreA s

theorem zero_edge {u v : Vertex h r} (hne : u ≠ v)
    (hu : wt u v = 0) (hv : wt v u = 0) :
    slot u = slot v ∧ (anchor (slot u) = u ∨ anchor (slot u) = v) := by
  have c (a b : Row h r) (hc : cross a b = 0) :
      left a = right b ∧ (anchor (left a) = .inl a ∨ anchor (left a) = .inr b) := by
    have he := (cross_zero a b).mp hc
    refine ⟨he, ?_⟩
    rcases a with (u | i | j) | i
    · exact .inl rfl
    · right
      rcases b with b | b
      · exact congrArg coreB (show small i = b from he)
      · simp [left, right, small, big] at he
    · exact .inl rfl
    · right
      rcases b with b | b
      · exact congrArg coreB (show small i = b from he)
      · simp [left, right, small, big] at he
  rcases u with a | a <;> rcases v with b | b
  · have e := same_wt a b
    simp only [wt] at hu hv
    rw [hu, hv, if_neg (show a ≠ b from fun h => hne (congrArg Sum.inl h))] at e
    contradiction
  · exact c a b hu
  · obtain ⟨he, ha⟩ := c b a hv
    change right a = left b ∧ (anchor (right a) = _ ∨ anchor (right a) = _)
    rw [← he]
    exact ⟨rfl, ha.symm⟩
  · have e := same_wt a b
    simp only [wt] at hu hv
    rw [hu, hv, if_neg (show a ≠ b from fun h => hne (congrArg Sum.inr h))] at e
    contradiction

theorem gap_zero {z : Vertex h r → R} (hz : raw z ≠ 0) {u v : Vertex h r}
    (he : z u = z v) : wt u v = 0 := by
  by_contra h
  apply hz
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [he, sub_self, zero_pow h]

/-- Every disjoint collection of coincidences injects into the zero-edge slots. -/
theorem slot_injective {J : Type*} (e : J × Bool ↪ Vertex h r)
    (he : ∀ j, wt (e (j,false)) (e (j,true)) = 0 ∧ wt (e (j,true)) (e (j,false)) = 0) :
    Function.Injective (fun j => slot (e (j,false))) := by
  have aux (j : J) : ∃ b, anchor (slot (e (j,false))) = e (j,b) := by
    rcases (zero_edge (e.injective.ne (by simp)) (he j).1 (he j).2).2 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  intro i j hij
  obtain ⟨a, ha⟩ := aux i
  obtain ⟨b, hb⟩ := aux j
  exact congrArg Prod.fst (e.injective (ha.symm.trans ((congrArg anchor hij).trans hb)))

theorem too_many {J : Type*} [Fintype J] (e : J × Bool ↪ Vertex h r) (z : Vertex h r → R)
    (he : ∀ j, z (e (j,false)) = z (e (j,true))) (hc : 1+h+r < Fintype.card J) :
    raw z = 0 := by
  by_contra hz
  have hi := slot_injective e (fun j => ⟨gap_zero hz (he j), gap_zero hz (he j).symm⟩)
  exact (not_le_of_gt hc) ((Fintype.card_le_of_injective _ hi).trans_eq card_slot)

end FQHEResearch.JainA08Graph
