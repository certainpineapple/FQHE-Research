import FQHEResearch.StaticD06CancelOsc
import FQHEResearch.StaticD06BareBound
import FQHEResearch.StaticD06Assemble

/-! Uniform comparison (D.39)–(D.40) for the actual oscillator form. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four Filter Topology
noncomputable section

theorem loss_zero (D n : ℕ) :
    Tendsto (fun M => loss (M-n) D) atTop (𝓝 0) := by
  have h : Tendsto (fun M : ℕ => M-n-3) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (N+n+3)] with M hM
    omega
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 < 1)).comp h
  simpa only [mul_zero] using (ht.const_mul ((4^(D+4):ℝ)^2)).const_mul 7

def tolerance (p M : ℕ) := rate p M * (6 * bareLimit p)

theorem tolerance_zero (p : ℕ) : Tendsto (tolerance p) atTop (𝓝 0) := by
  simpa only [zero_mul] using (loss_zero (cutoff p) p).mul_const (6 * bareLimit p)

theorem comparison_osc {p M : ℕ} (hp : 3 ≤ p) (hm : cutoff p ≤ M)
    (hb : loss M (cutoff p) < 1) (hr : rate p M < 1)
    {x : P 4} (hx : Relative 4 M x) (hs : Physical p x) :
    |oscConnected p M x - separated p M x| ≤ tolerance p M * fockMass M x := by
  have h : p ≤ M := by unfold cutoff at hm; omega
  obtain ⟨Y,hy⟩ := optimal_family hp h hs hx
  have hu := upper_comparison h hx hy hb hr
  have hl := lower_comparison h hx hy
  rw [connected_difference hp hm hs hx,tolerance,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bare_total hp h hs hx) (rate_nonneg _ _))
  rw [abs_le]
  constructor <;> linarith only [hu,hl]

theorem eventual_comparison {p : ℕ} (hp : 3 ≤ p) :
    ∀ᶠ M in atTop, ∀ x, Relative 4 M x → Physical p x →
      |oscConnected p M x - separated p M x| ≤ tolerance p M * fockMass M x := by
  have h₁ := (loss_zero (cutoff p) 0).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have h₂ := (loss_zero (cutoff p) p).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop (cutoff p),h₁,h₂] with M hm hb hr
  intro x hx hs
  exact comparison_osc hp hm hb hr hx hs

end
end FQHEResearch.StaticD06
