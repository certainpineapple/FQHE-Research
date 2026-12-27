import FQHEResearch.JainA08GraphTight

/-! In a minimal-order term the physical centers determine graph slots.
Ordinary pairs and the h small stars use all vertices of their slot. -/

namespace FQHEResearch.JainA08Graph
variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

def lab (π : Equiv.Perm (Vertex h r)) (v : Vertex h r) := center (π.symm v)

theorem lab_apply (π : Equiv.Perm (Vertex h r)) (u : Vertex h r) :
    lab π (π u) = center u := by simp [lab]

theorem Tight.center_slot (ht : Tight π) (s : Slot h r) (u : Vertex h r)
    (hu : center u = place s) : slot (π u) = slot (π (coreA s)) := by
  rcases u with (a | i) | (a | i)
  · have ha : a = s := place_inj (show place a = _ from hu)
    subst a; rfl
  · have ha := (center_extraA s i).mp hu.symm
    subst s; exact ht.hitA i
  · have ha : a = s := place_inj (show place a = _ from hu)
    subst a; exact (ht.paired.slots s).symm
  · obtain ⟨hi, rfl⟩ := (center_extraB s i).mp hu.symm
    exact ht.hitB i hi

theorem Tight.lab_slot (ht : Tight π) {v w : Vertex h r} (he : lab π v = lab π w) :
    slot v = slot w := by
  obtain ⟨u, rfl⟩ := π.surjective v
  obtain ⟨z, rfl⟩ := π.surjective w
  rw [lab_apply, lab_apply] at he
  by_cases hx : ∃ s : Slot h r, center u = place s
  · obtain ⟨s, hs⟩ := hx
    exact (ht.center_slot s u hs).trans (ht.center_slot s z (he.symm.trans hs)).symm
  have extra (v : Vertex h r) (hv : center v = center u) : ∃ i, v = extraB i := by
    rcases v with (s | i) | (s | i)
    · exact (hx ⟨s, hv.symm⟩).elim
    · exact (hx ⟨small i, hv.symm⟩).elim
    · exact (hx ⟨s, hv.symm⟩).elim
    · exact ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := extra u rfl
  obtain ⟨j, rfl⟩ := extra z he.symm
  rw [show i = j from center_B_inj he]

theorem Tight.special_three (ht : Tight π) (s : Slot h r) (hh : 0 < h) (hs : r ≤ place s) :
    ∃ x y z : Vertex h r, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      lab π x = place s ∧ lab π y = place s ∧ lab π z = place s ∧
      slot x = slot (π (coreA s)) ∧ slot y = slot x ∧ slot z = slot x := by
  have hex : ∃ u : Vertex h r, center u = place s ∧ u ≠ coreA s ∧ u ≠ coreB s := by
    rcases s with u | i | j
    · exact ⟨extraB ⟨0, hh⟩, by simp [extraB, center, place], by simp [extraB, coreA],
        by simp [extraB, coreB]⟩
    · exact ⟨extraA i, rfl, by simp [extraA, coreA], by simp [extraA, coreB]⟩
    · exact (not_le_of_gt j.isLt hs).elim
  obtain ⟨u, hu, ha, hb⟩ := hex
  refine ⟨π (coreA s), π (coreB s), π u, π.injective.ne (by simp [coreA, coreB]),
    π.injective.ne ha.symm, π.injective.ne hb.symm, ?_, ?_, ?_, rfl,
    (ht.paired.slots s).symm, ht.center_slot s u hu⟩
  · rw [lab_apply]; rfl
  · rw [lab_apply]; rfl
  · rw [lab_apply]; exact hu

theorem Paired.hit_slot (hp : Paired π) (g : Slot h r) :
    ∃ s, slot (π (coreA s)) = g :=
  (Finite.surjective_of_injective hp.inj) g

theorem in_regular (v : Vertex h r) (j : Fin r) (he : slot v = regular j) :
    v = coreA (regular j) ∨ v = coreB (regular j) := by
  rcases v with (s | i) | (s | i)
  · exact .inl (congrArg coreA he)
  · simp [slot, left, right, big, small, regular] at he
  · exact .inr (congrArg coreB he)
  · simp [slot, left, right, big, small, regular] at he

theorem Tight.special_not_regular (ht : Tight π) (s : Slot h r) (j : Fin r)
    (hh : 0 < h) (hs : r ≤ place s) : slot (π (coreA s)) ≠ regular j := by
  intro he
  obtain ⟨x, y, z, hxy, hxz, hyz, _, _, _, hx, hy, hz⟩ := ht.special_three s hh hs
  have hx' := hx.trans he
  rcases in_regular x j hx' with ex | ex <;>
    rcases in_regular y j (hy.trans hx') with ey | ey <;>
    rcases in_regular z j (hz.trans hx') with ez | ez <;> simp_all

theorem Tight.regular_labels (ht : Tight π) (j : Fin r) :
    lab π (coreA (regular j)) = lab π (coreB (regular j)) ∧
      (0 < h → lab π (coreA (regular j)) < r) := by
  obtain ⟨s, he⟩ := ht.paired.hit_slot (regular j)
  have ht' : 0 < h → place s < r :=
    fun hh => lt_of_not_ge fun hs => ht.special_not_regular s j hh hs he
  have hx : lab π (π (coreA s)) = place s := by rw [lab_apply]; rfl
  have hy : lab π (π (coreB s)) = place s := by rw [lab_apply]; rfl
  have hn := π.injective.ne (show coreA s ≠ coreB s by simp [coreA, coreB])
  rcases in_regular _ j he with ex | ex <;>
    rcases in_regular _ j ((ht.paired.slots s).symm.trans he) with ey | ey <;>
    rw [ex] at hx hn <;> rw [ey] at hy hn <;> first | contradiction | simpa [hx, hy] using ht'

end FQHEResearch.JainA08Graph
