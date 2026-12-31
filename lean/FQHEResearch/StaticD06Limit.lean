import FQHEResearch.StaticD06Width
import FQHEResearch.StaticD06TwoNinths

/-! Passing from a uniform bound on expectation values to the two
subsequential limits. The lower endpoint need only be approached. -/

namespace FQHEResearch.StaticD06
open Filter Topology
noncomputable section

def subsequence (s : ℕ → Set ℝ) (ε : ℕ) : ℕ → ℝ := fun n => width (s (2*n + ε))

def Approx (p M : ℕ) (s : Set ℝ) (δ : ℝ) : Prop :=
  (∀ t ∈ s, ∃ u ∈ matchingValues p (M % 2), |t-u| ≤ δ) ∧
  ∀ a b, Fits p (M % 2) a b → ∃ t ∈ s,
    |t - bandEnergy p (mode p (M % 2) a b) / bandMass p (mode p (M % 2) a b)| ≤ δ

theorem parity_limit {p ε : ℕ} {s : ℕ → Set ℝ} {δ : ℕ → ℝ}
    (hp : 3 ≤ p) (hε : ε < 2)
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ M in atTop, Approx p M (s M) (δ M)) :
    Tendsto (subsequence s ε) atTop (𝓝 (prediction p ε)) := by
  have hsub : Tendsto (fun n : ℕ => 2*n+ε) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have hz : Tendsto (fun n => 2 * δ (2*n+ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδ.comp hsub).const_mul 2
  rw [Metric.tendsto_nhds]
  intro d hd
  filter_upwards [hsub.eventually h, hz.eventually (gt_mem_nhds hd)] with n hn hnd
  have he := width_estimate hp hn.1 hn.2
  rw [show (2*n+ε)%2 = ε by omega] at he
  rw [Real.dist_eq]
  exact he.trans_lt hnd

theorem both_limits {p : ℕ} {s : ℕ → Set ℝ} {δ : ℕ → ℝ}
    (hp : 3 ≤ p) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ M in atTop, Approx p M (s M) (δ M)) :
    Tendsto (subsequence s 0) atTop (𝓝 (prediction p 0)) ∧
    Tendsto (subsequence s 1) atTop (𝓝 (prediction p 1)) :=
  ⟨parity_limit hp (by decide) hδ h, parity_limit hp (by decide) hδ h⟩

theorem two_ninths_limits {s : ℕ → Set ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ M in atTop, Approx 4 M (s M) (δ M)) :
    Tendsto (subsequence s 0) atTop (𝓝 (19684/39429)) ∧
    Tendsto (subsequence s 1) atTop (𝓝 (5453/217646)) := by
  simpa only [two_ninths_even,two_ninths_odd] using both_limits (by decide : 3 ≤ 4) hδ h

end
end FQHEResearch.StaticD06
