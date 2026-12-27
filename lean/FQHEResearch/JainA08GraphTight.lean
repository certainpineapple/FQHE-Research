import FQHEResearch.JainA08GraphCollision

/-! Minimal possible order of the triple perturbations. Equality forces
each triple to use a whole zero-edge star. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

abbrev Adj (u v : Vertex h r) : Prop := wt u v = 0 ∧ wt v u = 0

theorem triple_cost {x y z : Vertex h r}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : Adj x y) :
    let t := (wt x z + wt z x) + (wt y z + wt z y)
    2 ≤ t ∧ (t = 2 ↔ slot z = slot x) := by
  have same (u v : Row h r) (hne : u ≠ v) :
      (if index u < index v then 2 else 0) + (if index v < index u then 2 else 0) = 2 := by
    rw [same_wt, if_neg hne]
  have hs := (zero_edge hxy he.1 he.2).1
  rcases x with a | a <;> rcases y with b | b
  · have e := same a b (fun h => hxy (congrArg Sum.inl h))
    simp only [Adj, wt] at he
    omega
  · change left a = right b at hs
    rcases z with c | c
    · have e := same a c (fun h => hxz (congrArg Sum.inl h))
      simp only [wt, e, zero_add, Nat.le_add_right, Nat.add_eq_left, cross_zero, slot,
        Sum.elim_inl, hs, true_and]
    · have e := same b c (fun h => hyz (congrArg Sum.inr h))
      simp [wt, e, cross_zero, slot]
      exact eq_comm
  · change right a = left b at hs
    rcases z with c | c
    · have e := same b c (fun h => hyz (congrArg Sum.inl h))
      simp [wt, e, cross_zero, slot]
    · have e := same a c (fun h => hxz (congrArg Sum.inr h))
      simp [wt, e, cross_zero, slot, hs]
      exact eq_comm
  · have e := same a b (fun h => hxy (congrArg Sum.inr h))
    simp only [Adj, wt] at he
    omega

def budget (h : ℕ) : ℕ := ∑ i : Fin h, (2 + if i.val = 0 then 2 else 0)

/-- In a leading contribution the third label has the same slot as both
vertices of its coincident pair. -/
structure Tight (π : Equiv.Perm (Vertex h r)) : Prop where
  paired : Paired π
  hitA : ∀ i, slot (π (extraA i)) = slot (π (coreA (small i)))
  hitB : ∀ i : Fin h, i.val = 0 → slot (π (extraB i)) = slot (π (coreA big))

private theorem Paired.triples (hp : Paired π) (i : Fin h) :
    let m := triple π (small i) (extraA i)
    let b := triple π big (extraB i)
    (2 ≤ m ∧ (m = 2 ↔ slot (π (extraA i)) = slot (π (coreA (small i))))) ∧
    (2 ≤ b ∧ (b = 2 ↔ slot (π (extraB i)) = slot (π (coreA big)))) := by
  constructor
  · exact triple_cost (π.injective.ne (by simp [coreA, coreB]))
      (π.injective.ne (by simp [coreA, extraA])) (π.injective.ne (by simp [coreB, extraA]))
      (hp (small i))
  · exact triple_cost (π.injective.ne (by simp [coreA, coreB]))
      (π.injective.ne (by simp [coreA, extraB])) (π.injective.ne (by simp [coreB, extraB]))
      (hp big)

theorem Tight.cost_eq_budget (ht : Tight π) : cost π = budget h := by
  rw [cost_eq ht.paired, budget]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hm, hb⟩ := ht.paired.triples i
  rw [hm.2.mpr (ht.hitA i)]
  by_cases hi : i.val = 0
  · rw [hb.2.mpr (ht.hitB i hi)]
  · simp [hi]

theorem Paired.tight_of_le (hp : Paired π) (hle : cost π ≤ budget h) : Tight π := by
  have H (i : Fin h) :
      triple π (small i) (extraA i) + (if i.val = 0 then triple π big (extraB i) else 0) =
      2 + (if i.val = 0 then 2 else 0) := by
    rw [cost_eq hp, budget] at hle
    have hmin (j : Fin h) : 2 + (if j.val = 0 then 2 else 0) ≤
        triple π (small j) (extraA j) + (if j.val = 0 then triple π big (extraB j) else 0) := by
      have ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ := hp.triples j
      split <;> omega
    exact le_antisymm (le_of_not_gt fun hgt =>
      (not_lt_of_ge hle) (Finset.sum_lt_sum (fun j _ => hmin j)
        ⟨i, Finset.mem_univ i, hgt⟩)) (hmin i)
  refine ⟨hp, ?_, ?_⟩
  · intro i
    obtain ⟨⟨h₁, h₃⟩, ⟨h₂, _⟩⟩ := hp.triples i
    apply h₃.mp
    specialize H i
    split at H <;> omega
  · intro i hi
    obtain ⟨⟨h₁, _⟩, ⟨h₂, h₃⟩⟩ := hp.triples i
    apply h₃.mp
    specialize H i
    rw [if_pos hi, if_pos hi] at H
    omega

theorem identity_tight : Tight (Equiv.refl (Vertex h r)) := by
  refine ⟨fun s => ⟨?_, rfl⟩, fun i => rfl, fun i _ => rfl⟩
  exact (cross_zero _ _).mpr rfl

end FQHEResearch.JainA08Graph
