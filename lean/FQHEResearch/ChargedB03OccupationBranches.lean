import FQHEResearch.ChargedB03Complete
import FQHEResearch.ChargedB03Occupations
import FQHEResearch.ChargedB03Spin

/-! The two ordinary highest vectors and all their descendants
belong to the indicated projected occupation spaces. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert
open Exciton hiding Peak

variable {n p : ℕ}

theorem upper_occupation (hn : 4 ≤ n) {x : State n p}
    (hx : polynomial _ _ x = upperHole n p) :
    x ∈ occupationSpace (2*n) p (n-1) n := by
  change polynomial _ _ x ∈ filled (2*n) p (n-1) n
  rw [hx]
  exact block_filled p (upperList n) (by omega) (by omega)

theorem lower_occupation (hn : 4 ≤ n) {x : State n p}
    (hx : polynomial _ _ x = lowerHole hn p) :
    x ∈ occupationSpace (2*n) p (n-1) (n-1) := by
  change polynomial _ _ x ∈ filled (2*n) p (n-1) (n-1)
  rw [hx]
  exact block_filled p (lowerList hn) (by omega) (by omega)

theorem upper_branch_occupation (hn : 4 ≤ n) (hp : 1 ≤ p) {x : State n p}
    (hx : polynomial _ _ x = upperHole n p) :
    branch (n+1) x ≤ occupationSpace (2*n) p (n-1) n :=
  branch_le (occupation_invariant hp (by omega)).lower (upper_occupation hn hx)

theorem lower_branch_occupation (hn : 4 ≤ n) (hp : 1 ≤ p) {x : State n p}
    (hx : polynomial _ _ x = lowerHole hn p) :
    branch (n-1) x ≤ occupationSpace (2*n) p (n-1) (n-1) :=
  branch_le (occupation_invariant hp (by omega)).lower (lower_occupation hn hx)

theorem complete_occupied (hn : 4 ≤ n) (hp : 1 ≤ p)
    {g : ℕ → ℝ} {g6 : ℝ}
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    ∃ x y z : State n p, Identified hn p x y z ∧
      Multiplet (n+1) (n+2) x ∧ Multiplet (n-1) n y ∧ Multiplet (n-3) (n-2) z ∧
      Decomposition n p g g6 x y z ∧
      branch (n+1) x ≤ occupationSpace (2*n) p (n-1) n ∧
      branch (n-1) y ≤ occupationSpace (2*n) p (n-1) (n-1) := by
  obtain ⟨x,y,z,h,hx,hy,hz,hd⟩ := complete_single_hole hn hp hg hg6
  exact ⟨x,y,z,h,hx,hy,hz,hd,upper_branch_occupation hn hp h.upper,
    lower_branch_occupation hn hp h.lower⟩

end FQHEResearch.SingleHole
