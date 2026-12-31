import FQHEResearch.StaticD06Coordinates
import FQHEResearch.StaticD06Trial

/-! Uniform truncation at k = 6 via (D.45)–(D.46). -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

theorem lift_bound (j : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1) :
    mass (w j) (lift j r s) ≤ 7 * (j.factorial : ℝ) := by
  rw [mass_lift, mul_comm (7:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (fact_pos j).le
  have h₁ : (r+2*s)^2 / (j+1:ℝ) ≤ 4 := by
    apply (div_le_iff₀ (by positivity : 0 < (j+1:ℝ))).mpr
    nlinarith [show r+2*s ≤ 2 by linarith, show (0:ℝ) ≤ j by positivity]
  have h₂ : 4*s^2 / ((j+1:ℝ)*(j+2)) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (j+1:ℝ)*(j+2))).mpr
    nlinarith [show s ≤ 1 by linarith, show (0:ℝ) ≤ j by positivity]
  linarith

theorem bounded_minimizer (p j : ℕ) :
    ∃ y ∈ oneLow, minimum (single p j) oneLow = single p j y ∧
      mass (w j) y ≤ 7 * (j.factorial : ℝ) := by
  by_cases hj : j + 2 ≤ p - 1
  · let D := 1 + u j + v p j
    have hu := u_pos j
    have hv := v_pos p j
    have hD : 0 < D := by unfold D; positivity
    let r := u j / D
    let s := v p j / D
    have hrs : r+s ≤ 1 := by
      rw [show r+s = (u j + v p j)/D from (add_div _ _ _).symm, div_le_iff₀ hD]
      unfold D
      linarith
    refine ⟨lift j r s, rfl, minimum_eq (S := oneLow) rfl ?_,
      lift_bound j (div_nonneg hu.le hD.le) (div_nonneg hv.le hD.le) hrs⟩
    intro x hx
    rw [single_cost hj (show lift j r s ∈ oneLow from rfl), single_cost hj hx,
      alpha_lift, beta_lift]
    exact mul_le_mul_of_nonneg_left (cost_min hu hv _ _) (by positivity)
  · have ht : ¬j+4 ≤ p-1 := by omega
    refine ⟨lift j 1 0, rfl, minimum_eq (S := oneLow) rfl ?_,
      lift_bound j zero_le_one le_rfl (by norm_num)⟩
    intro x _
    have hz : single p j (lift j 1 0) = 0 := by
      rw [single_eq, if_neg hj, if_neg ht]
      simp [lift, show (j+1:ℝ) ≠ 0 by positivity]
    rw [hz]
    exact (single_form p j).nonneg x

theorem excess_le (p j k : ℕ) : excess p j k ≤ 7 * (2:ℝ)^k / k.factorial := by
  obtain ⟨y,hy,hm,hb⟩ := bounded_minimizer p j
  exact trial_bound p j k y hy hm hb

theorem tail {k : ℕ} (hk : 7 ≤ k) : 7 * (2:ℝ)^k / k.factorial ≤ 8/45 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    refine le_trans ?_ ih
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hk' : (7:ℝ) ≤ k := by exact_mod_cast hk
    have hf := fact_pos k
    rw [div_le_div_iff₀ (mul_pos (by positivity) hf) hf]
    have hm := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ (k:ℝ)+1 by linarith)
      (show (0:ℝ) ≤ 7 * 2^k * k.factorial by positivity)
    linarith only [hm]

theorem excess_tail (p j : ℕ) {k : ℕ} (hk : 7 ≤ k) : excess p j k ≤ 8/45 :=
  (excess_le p j k).trans (tail hk)

end
end FQHEResearch.StaticD06
