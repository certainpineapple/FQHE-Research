import FQHEResearch.JainA08GraphMatching

/-! A specialization testing the top nonzero pairing of each graph.
Every slot has a pair at its center. If h > 0, put an extra nearby point
at each of the h+1 special centers, and keep the other h−1 points free. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

variable {h r : ℕ}

def place : Slot h r → ℕ
  | .inl _ => r
  | .inr (.inl i) => r + 1 + i.val
  | .inr (.inr j) => j.val

theorem place_inj : Function.Injective (@place h r) := by
  rintro (u | i | j) (v | k | l) <;> simp [place] <;> omega

def center : Vertex h r → ℕ
  | .inl (.inl s) | .inr (.inl s) => place s
  | .inl (.inr i) => place (small i : Slot h r)
  | .inr (.inr i) => if i.val = 0 then r else r + h + 1 + i.val

def offset : Vertex h r → ℕ
  | .inl (.inl _) | .inr (.inl _) => 0
  | _ => 1

theorem center_extraA (s : Slot h r) (i : Fin h) :
    place s = center (extraA i : Vertex h r) ↔ s = small i :=
  by change place s = place (small i) ↔ _; exact place_inj.eq_iff

theorem center_extraB (s : Slot h r) (i : Fin h) :
    place s = center (extraB i : Vertex h r) ↔ i.val = 0 ∧ s = big := by
  rcases s with u | k | l <;> simp [center, place, extraB, big] <;> split <;> omega

theorem center_AB (i j : Fin h) :
    center (extraA i : Vertex h r) ≠ center (extraB j : Vertex h r) := by
  simp [center, extraA, extraB, place, small]
  split <;> omega

theorem center_A_inj : Function.Injective (fun i : Fin h => center (extraA i : Vertex h r)) :=
  fun i j he => by
    change place (small i : Slot h r) = place (small j) at he
    simpa [small] using place_inj he

theorem center_B_inj : Function.Injective (fun i : Fin h => center (extraB i : Vertex h r)) := by
  intro i j he
  simp only [center, extraB] at he
  split_ifs at he <;> omega

theorem wt_self (u : Vertex h r) : wt u u = 0 := by
  rcases u with a | b <;> simp [wt]

/-- On the original labelling, only zero edges join identical positions. -/
theorem identical_zero (u v : Vertex h r) (hc : center u = center v)
    (hoff : offset u = offset v) : wt u v = 0 := by
  rcases u with (a | i) | (b | j) <;> rcases v with (c | k) | (d | l)
  all_goals try (simp only [offset] at hoff; contradiction)
  all_goals try exact rfl
  · rw [show a = c from place_inj hc]; exact wt_self _
  · exact (cross_zero _ _).mpr (place_inj hc)
  · rw [show i = k from center_A_inj hc]; exact wt_self _
  · exact False.elim (center_AB i l hc)
  · rw [show b = d from place_inj hc]; exact wt_self _
  · rw [show j = l from center_B_inj hc]; exact wt_self _

def pairEmb : Slot h r × Bool ↪ Vertex h r where
  toFun z := if z.2 then coreB z.1 else coreA z.1
  inj' := by
    rintro ⟨s, (_|_)⟩ ⟨t, (_|_)⟩ <;> simp [coreA, coreB]

/-- π sends positions to graph vertices. -/
def Paired (π : Equiv.Perm (Vertex h r)) : Prop :=
  ∀ s, wt (π (coreA s)) (π (coreB s)) = 0 ∧ wt (π (coreB s)) (π (coreA s)) = 0

theorem Paired.inj {π : Equiv.Perm (Vertex h r)} (hp : Paired π) :
    Function.Injective (fun s => slot (π (coreA s))) :=
  slot_injective (pairEmb.trans π.toEmbedding) hp

theorem Paired.slots {π : Equiv.Perm (Vertex h r)} (hp : Paired π) (s : Slot h r) :
    slot (π (coreA s)) = slot (π (coreB s)) :=
  (zero_edge (π.injective.ne (by simp [coreA, coreB])) (hp s).1 (hp s).2).1

end FQHEResearch.JainA08Graph
