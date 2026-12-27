import FQHEResearch.JainA08RootBounds
import FQHEResearch.JainA02AllHigher

/-! Paper I, §§23 and 25. The even and odd expressions for the
relative order are exactly the shifted occupancies of Eq. (11). -/

namespace FQHEResearch.JainA08AllOrders
open FQHEResearch.JainA08Root
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainA02AllHigher

theorem even_minimum (m : ℕ) :
    subsetMinimum 1 (2*m) - 2*m = 3*m*(m-1) := by
  change shiftedMinimum 1 (2*m) - 2*m = _
  rw [shiftedMinimum_even,one_mul]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2*m.succ-1 = 2*m+1 by omega,Nat.succ_sub_one]
    rw [show (m+1)*(2*m+1 + (m+1)) = 3*(m+1)*m + 2*(m+1) by ring]
    omega

theorem odd_minimum (m : ℕ) :
    subsetMinimum 1 (2*m+1) - (2*m+1) = 3*m*m-1 := by
  change shiftedMinimum 1 (2*m+1) - (2*m+1) = _
  rw [shiftedMinimum_succ,shiftedMinimum_even,one_mul,one_mul,show (2*m+1)/2=m by omega]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2*m.succ-1 = 2*m+1 by omega]
    rw [show (m+1)*(2*m+1 + (m+1)) + (2*(m+1)+(m+1)) =
      3*(m+1)*(m+1) + 2*(m+1) by ring]
    omega

theorem order_formula (p s : ℕ) (hp : 1 ≤ p) (hs : 2 ≤ s) :
    subsetMinimum p s - s =
      (p-1)*s.choose 2 + if Even s then 3*(s/2)*(s/2-1) else 3*(s/2)*(s/2)-1 := by
  have he := all_cut_remultiply 1 p s (by decide) hp hs
  simp only [Nat.sub_self,Nat.zero_mul,Nat.sub_zero] at he
  rw [← he]
  congr 1
  split
  · rename_i h
    rw [Nat.even_iff] at h
    exact (congrArg (fun a => subsetMinimum 1 a - a)
      (show s=2*(s/2) by omega)).trans (even_minimum (s/2))
  · rename_i h
    rw [Nat.even_iff] at h
    exact (congrArg (fun a => subsetMinimum 1 a - a)
      (show s=2*(s/2)+1 by omega)).trans (odd_minimum (s/2))

end FQHEResearch.JainA08AllOrders
