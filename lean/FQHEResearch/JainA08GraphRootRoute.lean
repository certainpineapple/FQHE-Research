import FQHEResearch.JainA08GraphRootRows

/-! A choice of which star comes first and a permutation of the r
ordinary slots determine the order of all components. -/

namespace FQHEResearch.JainA08Graph

variable {r : ℕ}

def route (b : Bool) (p : Equiv.Perm (Fin r)) : Slot 1 r → Slot 1 r
  | .inl _ => if b then small 0 else big
  | .inr (.inl _) => if b then big else small 0
  | .inr (.inr j) => regular (p j)

theorem route_inverse (b : Bool) (p : Equiv.Perm (Fin r)) (s : Slot 1 r) :
    route b p.symm (route b p s) = s := by
  rcases s with ⟨⟩ | i | j
  · cases b <;> rfl
  · rw [Subsingleton.elim i 0]; cases b <;> rfl
  · simp [route,regular]

def routing (b : Bool) (p : Equiv.Perm (Fin r)) : Equiv.Perm (Slot 1 r) :=
  ⟨route b p, route b p.symm, route_inverse b p, route_inverse b p.symm⟩

def rowOrder (b : Bool) (p : Equiv.Perm (Fin r)) : Equiv.Perm (Row 1 r) :=
  Equiv.sumCongr (routing b p) (Equiv.refl _)

def arrange (b : Bool) (p : Equiv.Perm (Fin r)) : Equiv.Perm (Vertex 1 r) :=
  let g := rowOrder b p
  if b then (Equiv.sumCongr g g).trans (Equiv.sumComm _ _) else Equiv.sumCongr g g

theorem arrange_slot (b : Bool) (p : Equiv.Perm (Fin r)) (v : Vertex 1 r) :
    slot (arrange b p v) = route b p (slot v) := by
  rcases v with (s | i) | (s | i)
  · cases b <;> rfl
  · rw [Subsingleton.elim i 0]; cases b <;> rfl
  · cases b <;> rfl
  · rw [Subsingleton.elim i 0]; cases b <;> rfl

theorem arrange_move (b : Bool) (p : Equiv.Perm (Fin r)) : IsMove (arrange b p) := by
  cases b
  · apply move_rows
    rintro ((a|i|j)|k) ((a'|i'|j')|k')
    all_goals simp [cross,left,right,rowOrder,routing,route,big,small,isSmall]
    all_goals split_ifs <;> omega
  · apply move_reverse
    rintro ((a|i|j)|k) ((a'|i'|j')|k')
    all_goals simp [cross,left,right,rowOrder,routing,route,big,small,isSmall,eq_comm]
    all_goals split_ifs <;> omega

end FQHEResearch.JainA08Graph
