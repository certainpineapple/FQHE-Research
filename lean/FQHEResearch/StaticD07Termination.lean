import FQHEResearch.StaticD07Gate

/-! The search terminates for every positive gap, without any size-uniform bound. -/

namespace FQHEResearch.StaticD07
open Filter Topology
noncomputable section

variable {ρ b A B δ : ℝ}

theorem a_limit (D g : ℕ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    Tendsto (a ρ D g) atTop (𝓝 0) := by
  obtain ⟨n,hn,hr⟩ := ((eventually_ge_atTop D).and
    ((etaRatio_limit ρ D).eventually_lt_const hρ')).exists
  simpa [a] using (eta_tail hρ hn hr).2.const_mul ((g-1:ℕ):ℝ)

theorem y_limit (D L g : ℕ) (hb : 0 ≤ b) (hb' : b < 1) :
    Tendsto (y b D L g) atTop (𝓝 0) := by
  obtain ⟨n,hn,hr⟩ := ((eventually_ge_atTop L).and
    ((tauRatio_limit b D L).eventually_lt_const hb')).exists
  simpa [y] using (tau_tail hb hn hr).2.const_mul (g:ℝ)

theorem error_limit (A B : ℝ) (D L g : ℕ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hb : 0 ≤ b) (hb' : b < 1) :
    Tendsto (fun n => error A B (a ρ D g n) (y b D L g n)) atTop (𝓝 0) := by
  have ha := a_limit D g hρ hρ'
  have hy := y_limit D L g hb hb'
  have ht := (((hy.const_mul 2).sqrt.const_mul 2).add hy).const_mul (2*B)
  simpa [error] using ((ha.const_mul 4).add ht).const_mul A

theorem eventually_gate (D L g : ℕ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Gate ρ b A B δ D L g n := by
  filter_upwards [eventually_gt_atTop (D+L), (etaRatio_limit ρ D).eventually_lt_const hρ',
    (tauRatio_limit b D L).eventually_lt_const hb',
    (a_limit D g hρ hρ').eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    (error_limit A B D L g hρ hρ' hb hb').eventually_lt_const (half_pos hδ)]
    with n hn hr hs ha he
  exact ⟨hn,hr,hs,ha,(test_iff hA hB (y_nonneg hb)).mpr he⟩

end
end FQHEResearch.StaticD07
