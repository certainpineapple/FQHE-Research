import FQHEResearch.JainA08GraphRootMove

/-! Realize row permutations and star leaf choices by graph automorphisms. -/

namespace FQHEResearch.JainA08Graph

variable {h r : ℕ}

theorem move_rows (p q : Equiv.Perm (Row h r))
    (he : ∀ a b, cross (p a) (q b) = cross a b) :
    IsMove (Equiv.sumCongr p q) := by
  refine ⟨?_, false, ?_⟩
  · rintro (a|a) (b|b)
    all_goals simp [edge, wt, same_wt, he]
  · rintro (a|a) <;> rfl

theorem move_reverse (p : Equiv.Perm (Row h r))
    (he : ∀ a b, cross (p b) (p a) = cross a b) :
    IsMove ((Equiv.sumCongr p p).trans (Equiv.sumComm _ _)) := by
  refine ⟨?_, true, ?_⟩
  · rintro (a|a) (b|b)
    all_goals simp [edge, wt, same_wt, he]
  · rintro (a|a) <;> rfl

def swapLeaf (b : Bool) (s : Slot 1 r) : Equiv.Perm (Row 1 r) :=
  if b then Equiv.swap (.inr 0) (.inl s) else Equiv.refl _

def leaves (r : ℕ) (a b : Bool) : Equiv.Perm (Vertex 1 r) :=
  Equiv.sumCongr (swapLeaf a (small 0)) (swapLeaf b big)

theorem swap_same {I : Type*} (f : Row 1 r → I) (s : Slot 1 r)
    (hf : f (.inl s) = f (.inr 0)) (b : Bool) (x : Row 1 r) :
    f (swapLeaf b s x) = f x := by
  cases b
  · rfl
  change f (Equiv.swap (.inr 0) (.inl s) x) = f x
  by_cases h : x = .inr 0
  · rw [h,Equiv.swap_apply_left,hf]
  by_cases k : x = .inl s
  · rw [k,Equiv.swap_apply_right,hf]
  rw [Equiv.swap_apply_of_ne_of_ne h k]

theorem leaves_slot (a b : Bool) (v : Vertex 1 r) : slot (leaves r a b v) = slot v := by
  rcases v with x|x
  · exact swap_same left _ rfl a x
  · exact swap_same right _ rfl b x

theorem leaves_move (r : ℕ) (a b : Bool) : IsMove (leaves r a b) := by
  apply move_rows
  intro x y
  unfold cross
  rw [swap_same left (small 0) rfl,swap_same right big rfl]

theorem leaves_extraA (a b : Bool) :
    leaves r a b (extraA 0) = if a then coreA (small 0) else extraA 0 := by
  cases a <;> simp [leaves,swapLeaf,coreA,extraA]

theorem leaves_extraB (a b : Bool) :
    leaves r a b (extraB 0) = if b then coreB big else extraB 0 := by
  cases b <;> simp [leaves,swapLeaf,coreB,extraB]

end FQHEResearch.JainA08Graph
