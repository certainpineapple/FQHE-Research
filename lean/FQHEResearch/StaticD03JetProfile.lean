import FQHEResearch.StaticD03FrameTaylor
import FQHEResearch.StaticD03ReverseModes

/-! Support and angular charge of every nonzero jet. These bounds
include the two endpoints of the excited shell. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart
noncomputable section

variable {N : ℕ} {x : Orb} {b q : Bool}

def allowed (N : ℕ) (u : Powers) := u.z ≤ N+1 ∧ u.bar ≤ 1

theorem local_allowed (hx : valid N x) (hn : 0 < N)
    (hc : Chart.coeff x b (1/N) ≠ 0) :
    allowed N (powers x b) ∧ charge (powers x b) = (deficit x:ℤ) - 1 := by
  obtain ⟨j,r⟩ := x
  cases j <;> cases b <;>
    simp [valid, level, Chart.coeff, powers, deficit, allowed, charge] at *
  all_goals try omega
  all_goals by_cases h : r = N+2
  · subst r
    push_cast at hc
    exfalso
    apply hc
    field_simp
  · omega

def oriented (N : ℕ) (q : Bool) (x : Orb) :=
  if q then deficit x else N+2-deficit x

theorem profile_allowed (hx : valid N x) (hn : 0 < N)
    (hc : coefficient N q x b ≠ 0) :
    allowed N (profileOf N q x b) ∧ charge (profileOf N q x b) = (oriented N q x:ℤ) - 1 := by
  have hv : valid N (localOrb N x) := by
    unfold localOrb
    split
    · exact hx
    · exact valid_mirror _ _
  unfold coefficient at hc
  dsimp only at hc
  obtain ⟨h,h'⟩ := local_allowed hv hn (left_ne_zero_of_mul hc)
  have := mirror_deficit hx
  unfold allowed at *
  unfold charge at *
  cases q <;> cases he : left N x <;>
    simp only [profileOf, localOrb, he, turn, oriented, Bool.false_eq_true,
      if_true, if_false, reduceCtorEq] at * <;> omega

theorem signs_support {a b k : ℕ} (h : signs a b k ≠ 0) : k ≤ a+b := by
  by_contra! ht
  exact h (signs_above ht)

theorem piece_support (hn : 0 < N) {k h : ℕ} (u : Product)
    (hl : allowed N u.left) (hr : allowed N u.right) (i : Split k h)
    (hi : pieceJet N k h u i ≠ 0) :
    let v := profileJet k h u i
    v.z + v.bar ≤ 2*N+4 ∧
    charge v = charge u.left + charge u.right - k + h := by
  have he := (carrier_full (k := i.1.val) hn (max_le hl.1 hr.1) 0).2
  unfold pieceJet jet at hi
  rw [← he] at hi
  have ha := signs_support (right_ne_zero_of_mul hi)
  have hb := signs_support (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hi)))
  have hc := signs_support (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hi)))
  have hd := signs_support (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hi))))
  unfold allowed at *
  simp only [profileJet, exponent, charge]
  omega

end
end FQHEResearch.StaticD03.Sphere