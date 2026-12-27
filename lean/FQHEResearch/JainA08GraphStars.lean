import FQHEResearch.JainA08GraphLabels

/-! Labels forced by saturation of the pairing count. -/

namespace FQHEResearch.JainA08Graph
variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

theorem Tight.reg_inj (ht : Tight π) :
    Function.Injective (fun j => lab π (coreA (regular j))) := by
  intro j k hjk
  have he : (regular j : Slot h r) = regular k := ht.lab_slot hjk
  simpa [regular] using he

theorem Tight.outside (ht : Tight π) (hh : 0 < h) (v : Vertex h r)
    (hv : ∀ j, slot v ≠ regular j) : r ≤ lab π v := by
  by_contra! he
  let f : Fin r → Fin r := fun j => ⟨lab π (coreA (regular j)), (ht.regular_labels j).2 hh⟩
  have hi : Function.Injective f := fun _ _ e => ht.reg_inj (congrArg Fin.val e)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hi ⟨_, he⟩
  exact hv j (ht.lab_slot (show lab π v = lab π (coreA (regular j)) from
    (congrArg Fin.val hj).symm))

private theorem in_small (v : Vertex h r) (i : Fin h) (he : slot v = small i) :
    v = coreA (small i) ∨ v = coreB (small i) ∨ v = extraA i := by
  rcases v with (s | j) | (s | j)
  · exact .inl (congrArg coreA he)
  · right; right
    have hji : (small j : Slot h r) = small i := he
    simpa [small, extraA] using hji
  · exact .inr (.inl (congrArg coreB he))
  · simp [slot, right, big, small] at he

private theorem three_labels {V : Type*} {f : V → ℕ} {a b c x y z : V} {d : ℕ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : f x = d) (hy : f y = d) (hz : f z = d)
    (ex : x = a ∨ x = b ∨ x = c) (ey : y = a ∨ y = b ∨ y = c)
    (ez : z = a ∨ z = b ∨ z = c) : f a = f c ∧ f a = f b := by
  rcases ex with rfl | rfl | rfl <;> rcases ey with e | e | e <;>
    rcases ez with g | g | g <;> subst y z <;> first | contradiction | simp [hx, hy, hz]

theorem Tight.small_labels (ht : Tight π) (i : Fin h) :
    lab π (coreA (small i)) = lab π (extraA i) ∧
    lab π (coreA (small i)) = lab π (coreB (small i)) := by
  obtain ⟨s, he⟩ := ht.paired.hit_slot (small i)
  have hh : 0 < h := Nat.zero_lt_of_lt i.isLt
  have hs : r ≤ place s := by
    have H := ht.outside hh (π (coreA s)) (fun j => by rw [he]; simp [small, regular])
    rw [lab_apply] at H
    exact H
  obtain ⟨x,y,z,hxy,hxz,hyz,lx,ly,lz,ex,ey,ez⟩ := ht.special_three s hh hs
  have ex' := ex.trans he
  exact three_labels hxy hxz hyz lx ly lz (in_small _ i ex')
    (in_small _ i (ey.trans ex')) (in_small _ i (ez.trans ex'))

theorem Tight.big_zero (ht : Tight π) (hh : h = 0) :
    lab π (coreA big) = lab π (coreB big) := by
  subst h
  have aux (x : Vertex 0 r) (hx : slot x = big) : x = coreA big ∨ x = coreB big := by
    rcases x with (s | i) | (s | i)
    · exact .inl (congrArg coreA hx)
    · exact Fin.elim0 i
    · exact .inr (congrArg coreB hx)
    · exact Fin.elim0 i
  obtain ⟨s, he⟩ := ht.paired.hit_slot big
  have hn := π.injective.ne (show coreA s ≠ coreB s by simp [coreA, coreB])
  have el : lab π (π (coreA s)) = lab π (π (coreB s)) := by rw [lab_apply, lab_apply]; rfl
  rcases aux _ he with ex | ex <;>
    rcases aux _ ((ht.paired.slots s).symm.trans he) with ey | ey <;>
    rw [ex, ey] at el hn <;> first | contradiction | exact el | exact el.symm

end FQHEResearch.JainA08Graph
