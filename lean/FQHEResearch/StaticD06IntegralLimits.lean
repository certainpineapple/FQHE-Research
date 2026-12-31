import FQHEResearch.StaticD06Bridge

/-! D06 for the common integral definition of the connected width.
The finite pair rule and the two rational limits are transferred on a
tail where the physical and outgoing degrees are nonnegative. -/

namespace FQHEResearch.StaticD06
open StaticD05 StaticD05.Four Filter Topology
noncomputable section

variable {p ε : ℕ}

theorem integral_parity (hp : 3 ≤ p) (hε : ε < 2) :
    Tendsto (fun n => integralWidth p (2*n+ε)) atTop (𝓝 (prediction p ε)) := by
  apply (finite_pair_limits hp ε hε).1.congr'
  filter_upwards [eventually_ge_atTop p] with n hn
  exact (integral_width hp (by omega)).symm

set_option maxHeartbeats 700000 in
theorem integral_limits (hp : 3 ≤ p) :
    Tendsto (fun n => integralWidth p (2*n)) atTop (𝓝 (prediction p 0)) ∧
    Tendsto (fun n => integralWidth p (2*n+1)) atTop (𝓝 (prediction p 1)) :=
  by
    have he := integral_parity hp (by decide : 0 < 2)
    simp only [Nat.add_zero] at he
    exact ⟨he,integral_parity hp (by decide : 1 < 2)⟩

theorem integral_two_ninths :
    Tendsto (fun n => integralWidth 4 (2*n)) atTop (𝓝 (19684/39429)) ∧
    Tendsto (fun n => integralWidth 4 (2*n+1)) atTop (𝓝 (5453/217646)) := by
  simpa only [two_ninths_even,two_ninths_odd] using integral_limits (by decide : 3 ≤ 4)

/-- On the polar unit sphere with the signed sum over all subsets,
the limit equals the largest entry in the finite pair list (D.44). -/
theorem four_body_limit (hp : 3 ≤ p) (hε : ε < 2) :
    Tendsto (fun n => Sector.width 4 p (2*n+ε)) atTop (𝓝 (prediction p ε)) ∧
    IsGreatest ((fun t : ℕ × ℕ => scale p * excess p t.1 t.2) ''
      (↑(candidates p ε) : Set (ℕ × ℕ))) (prediction p ε) := by
  refine ⟨(finite_pair_limits hp ε hε).1.congr' ?_,prediction_finite hp ε⟩
  filter_upwards [eventually_ge_atTop p] with n hn
  exact (sector_width hp (by omega)).symm

theorem four_body_two_ninths :
    Tendsto (fun n => Sector.width 4 4 (2*n)) atTop (𝓝 (19684/39429)) ∧
    Tendsto (fun n => Sector.width 4 4 (2*n+1)) atTop (𝓝 (5453/217646)) := by
  rw [← two_ninths_even,← two_ninths_odd]
  exact ⟨(four_body_limit (by decide : 3 ≤ 4) (by decide : 0 < 2)).1,
    (four_body_limit (by decide : 3 ≤ 4) (by decide : 1 < 2)).1⟩

end
end FQHEResearch.StaticD06
