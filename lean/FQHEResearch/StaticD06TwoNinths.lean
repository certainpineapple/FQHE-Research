import FQHEResearch.StaticD06Certificate
import FQHEResearch.StaticD06Candidates

/-! All three unordered joint blocks at fermionic 2/9, including the
singular (3,3) block. The equations are checked over the integers. -/

namespace FQHEResearch.StaticD06
open StaticD03.TK

theorem two_ninths_singles : e 4 1 = 4/13 ∧ e 4 3 = 0 := by
  have h₁ := single_solution (p := 4) (j := 1) (d := 26) (b := 8)
    (vec [26,20,3]) (by decide +kernel)
  have h₃ := single_solution (p := 4) (j := 3) (d := 4) (b := 0)
    (vec [4,1,0]) (by decide +kernel)
  rw [h₁, h₃]
  norm_num [Nat.factorial]

theorem two_ninths_equal : excess 4 1 1 = 78736 / 118287 := by
  have h := joint_solution (p := 4) (j := 1) (k := 1) (d := 36396) (b := 46624)
    (mat [[36396,20632,2754],[20632,15472,2292],[2754,2292,351]]) (by decide +kernel)
  rw [excess, h, two_ninths_singles.1]
  norm_num [Nat.factorial]

theorem two_ninths_mixed : excess 4 1 3 = 10906 / 326469 := by
  have h := joint_solution (p := 4) (j := 1) (k := 3) (d := 401808) (b := 822336)
    (mat [[401808,43624,-10906],[308448,34192,-8548],[46248,5148,-1287]]) (by decide +kernel)
  rw [excess, h, two_ninths_singles.1, two_ninths_singles.2]
  norm_num [Nat.factorial]

theorem two_ninths_null : excess 4 3 3 = 0 := by
  have h := joint_solution (p := 4) (j := 3) (k := 3) (d := 16) (b := 0)
    (mat [[16,4,0],[4,1,0],[0,0,0]]) (by decide +kernel)
  rw [excess, h, two_ninths_singles.2]
  norm_num

theorem two_ninths_even : prediction 4 0 = 19684 / 39429 := by
  have h : peak 4 0 = 78736 / 118287 := by
    refine peak_eq (by decide : Allowed 4 0 1 1) two_ninths_equal fun j k hjk => ?_
    have hj : j = 1 ∧ k = 1 ∨ j = 1 ∧ k = 3 ∨ j = 3 ∧ k = 3 := by
      unfold Allowed at hjk
      omega
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [two_ninths_equal, two_ninths_mixed, two_ninths_null]
  rw [prediction, h]
  norm_num [scale, Nat.factorial]

theorem two_ninths_odd : prediction 4 1 = 5453 / 217646 := by
  have h : peak 4 1 = 10906 / 326469 := by
    refine peak_eq (by decide : Allowed 4 1 1 3) two_ninths_mixed fun j k hjk => ?_
    have hj : j = 1 ∧ k = 3 := by unfold Allowed at hjk; omega
    rcases hj with ⟨rfl,rfl⟩
    exact two_ninths_mixed.le
  rw [prediction, h]
  norm_num [scale, Nat.factorial]

end FQHEResearch.StaticD06
