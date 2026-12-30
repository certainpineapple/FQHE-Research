import FQHEResearch.StaticD03JetProfile
import FQHEResearch.StaticD03SpinorJet

/-! Restore the homogeneous spinor factor in the open chart.
The radial Gram entries integrate its continuous extension. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart StaticD01
noncomputable section

variable {N k h : ℕ}

def radius (N : ℕ) (x : Axis) := Real.sqrt (N*x.val) / Real.sqrt (1-x.val)

theorem restore (u : Powers) (hu : u.z+u.bar ≤ 2*N+4)
    (x : Axis) (hx : x.val < 1) :
    radius N x ^ (u.z+u.bar) * (Real.sqrt (1-x.val))^(2*N+4) = radialWave N u x := by
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  let d := u.z+u.bar
  have he : (Real.sqrt (1-x.val))^(2*N+4) =
      (Real.sqrt (1-x.val))^d * (Real.sqrt (1-x.val))^(2*N+4-d) := by
    rw [← pow_add, Nat.add_sub_of_le hu]
  rw [he, radius, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  rfl

def radialJet (N k h : ℕ) (u : Product) (x : Axis) :=
  ∑ i : Split k h, pieceJet N k h u i * radialWave N (profileJet k h u i) x

theorem spinor_radial (hn : 0 < N) (u : Product)
    (hl : allowed N u.left) (hr : allowed N u.right) (x : Axis) (hx : x.val < 1) :
    spinorJet N k h u (radius N x) * (Real.sqrt (1-x.val))^(2*N+4) =
      radialJet N k h u x := by
  rw [spinor_expansion hn k h u (max_le hl.1 hr.1), Finset.sum_mul, radialJet]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : pieceJet N k h u i = 0
  · simp [hi]
  rw [mul_assoc, restore _ (piece_support hn u hl hr i hi).1 x hx]

theorem radial_charge (hn : 0 < N) (q : Bool) (a : Chart.Pair) (b : Side)
    (hv : valid N a.1 ∧ valid N a.2) (hb : factor N q a b ≠ 0)
    (i : Split k h) (hi : pieceJet N k h (mono N q a b) i ≠ 0) :
    charge (profileJet k h (mono N q a b) i) =
    (oriented N q a.1:ℤ) + oriented N q a.2 - 2 - k + h := by
  unfold factor at hb
  obtain ⟨hl,el⟩ := profile_allowed hv.1 hn (left_ne_zero_of_mul hb)
  obtain ⟨hr,er⟩ := profile_allowed hv.2 hn (right_ne_zero_of_mul hb)
  rw [(piece_support hn (mono N q a b) hl hr i hi).2]
  simp only [mono,el,er]
  ring

end
end FQHEResearch.StaticD03.Sphere