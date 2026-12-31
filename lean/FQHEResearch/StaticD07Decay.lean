import FQHEResearch.StaticD07Ratios

/-! Geometric decay after the first strict ratio tests, and their eventual success. -/

namespace FQHEResearch.StaticD07
open Filter Topology
noncomputable section

theorem growth_limit (k d : ℕ) :
    Tendsto (fun n : ℕ => growth (n+d) k) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n+d : ℕ) : ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    simp only [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hk : Tendsto (fun n : ℕ => (k:ℝ) / (((n+d:ℕ):ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have hi := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hk).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at hi
  apply hi.congr'
  filter_upwards with n
  let x : ℝ := ((n+d:ℕ):ℝ) + 1
  change (1 - (k:ℝ)/x)⁻¹ = x / (x - k)
  have hx : x ≠ 0 := by unfold x; positivity
  rw [← div_self hx, ← sub_div, inv_div]

theorem etaRatio_limit (ρ : ℝ) (D : ℕ) : Tendsto (etaRatio ρ D) atTop (𝓝 ρ) := by
  simpa [etaRatio, Function.comp_def] using (growth_limit D 0).const_mul ρ

theorem tauRatio_limit (b : ℝ) (D L : ℕ) : Tendsto (tauRatio b D L) atTop (𝓝 b) := by
  simpa [tauRatio, Function.comp_def] using
    ((growth_limit D D).const_mul b).mul ((growth_limit L D).pow 2)

theorem geometric_tail {f : ℕ → ℝ} {c : ℝ} {n : ℕ} (hf : ∀ j, 0 ≤ f j) (hc : c < 1)
    (hs : ∀ m ≥ n, f (m+1) ≤ c * f m) :
    (∀ m ≥ n, f m ≤ f n) ∧ Tendsto f atTop (𝓝 0) := by
  constructor
  · intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hs m hm).trans ((mul_le_of_le_one_left (hf _) hc.le).trans ih)
  · apply Summable.tendsto_atTop_zero
    apply summable_of_ratio_norm_eventually_le hc
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Real.norm_of_nonneg (hf _), Real.norm_of_nonneg (hf _)]
    exact hs m hm

theorem eta_tail {ρ : ℝ} {D n : ℕ} (hρ : 0 ≤ ρ) (hn : D ≤ n) (hr : etaRatio ρ D n < 1) :
    (∀ m ≥ n, eta ρ D m ≤ eta ρ D n) ∧ Tendsto (eta ρ D) atTop (𝓝 0) :=
  geometric_tail (fun _ => eta_nonneg hρ) hr fun _ hm =>
    (eta_step hρ (hn.trans hm)).trans
      (mul_le_mul_of_nonneg_right (etaRatio_anti hρ hn hm) (eta_nonneg hρ))

theorem tau_tail {b : ℝ} {D L n : ℕ} (hb : 0 ≤ b) (hn : L ≤ n) (hr : tauRatio b D L n < 1) :
    (∀ m ≥ n, tau b D L m ≤ tau b D L n) ∧ Tendsto (tau b D L) atTop (𝓝 0) :=
  geometric_tail (fun _ => tau_nonneg hb) hr fun _ hm =>
    (tau_step hb (hn.trans hm)).trans
      (mul_le_mul_of_nonneg_right (tauRatio_anti hb hn hm) (tau_nonneg hb))

end
end FQHEResearch.StaticD07
