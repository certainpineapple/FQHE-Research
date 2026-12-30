import FQHEResearch.ChargedC01Count
import FQHEResearch.ChargedF03Limits
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Fixed hole number. The distinct-pole count already gives
the required leading coefficient. Extended nonnegative reals
allow a kernel whose dimension ratio grows without bound. -/

open Filter Topology
namespace FQHEResearch.ChargedC01
open ManyHoles

theorem scaled_distinct_term (h r : ℕ) (hr : r ≤ h) :
    Tendsto (fun s => scaled h s (s.choose r * (N s h+h-2*r).choose (h-r)))
      atTop (𝓝 ((h.choose r:ℝ) * 2^(h-r))) := by
  have he (s : ℕ) : N s h + h - 2*r = 2*s+(2*(h-r)+4) := by
    unfold N q
    omega
  have hc : Tendsto (fun s : ℕ => scaled r s (s.choose r)) atTop (𝓝 1) := by
    simpa using scaled_choose 1 0 r le_rfl
  have ht := ((tendsto_const_nhds (x := (h.choose r:ℝ))).mul hc).mul
    (scaled_choose 2 (2*(h-r)+4) (h-r) (by decide))
  simp only [scaled_product _ _ _ _ _ hr,he]
  simpa using ht

theorem scaled_distinct (h : ℕ) :
    Tendsto (fun s => scaled h s (distinctCount s h)) atTop (𝓝 (3^h)) := by
  have he : ∑ r ∈ Finset.range (h+1), ((h.choose r:ℝ) * 2^(h-r)) = 3^h := by
    simpa [show (1:ℝ)+2 = 3 by norm_num,mul_comm] using (add_pow (1:ℝ) 2 h).symm
  rw [← he]
  have hs (s) : scaled h s (distinctCount s h) =
      ∑ r ∈ Finset.range (h+1), scaled h s (s.choose r * (N s h+h-2*r).choose (h-r)) := by
    simp only [distinctCount,scaled,Nat.cast_sum,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  simp_rw [hs]
  exact tendsto_finset_sum _ fun r hr => scaled_distinct_term h r
    (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

theorem ratio_limit (h : ℕ) :
    Tendsto (fun s => (distinctCount s h : ℝ) / cfCount s h)
      atTop (𝓝 ((3/2:ℝ)^h)) := by
  rw [div_pow]
  apply ((scaled_distinct h).div (scaled_cfCount h) (by positivity)).congr'
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hf : (h.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero h)
  simp only [scaled,Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hs'),mul_div_mul_left _ _ hf]

theorem liminf_bound {p : ℕ} (hp : 1 ≤ p) (h : ℕ) (d : ℕ → ℕ)
    (hd : ∀ᶠ s in atTop, distinctCount s h ≤ d s) :
    ENNReal.ofReal ((3/2:ℝ)^h) ≤
      liminf (fun s => ENNReal.ofReal ((d s:ℝ) / Module.finrank ℂ (CF s h p))) atTop := by
  rw [← (ENNReal.tendsto_ofReal (ratio_limit h)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hd] with s hs
  rw [CF_finrank s h p hp]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg _))

end FQHEResearch.ChargedC01
