import FQHEResearch.ChargedF03Scale
import Mathlib.Data.Nat.Choose.Sum

/-! F.5 at the level of the three counting formulas, with a separate
limit for each summand. This result does not require the kernel equality. -/

open Filter Topology
namespace FQHEResearch.ManyHoles

theorem scaled_minCount (h : ℕ) :
    Tendsto (fun s => scaled h s (minCount s h)) atTop (𝓝 1) := by
  simpa [minCount,mu,Nat.add_assoc] using scaled_choose 1 (h+3) h le_rfl

theorem scaled_cfCount (h : ℕ) :
    Tendsto (fun s => scaled h s (cfCount s h)) atTop (𝓝 (2^h)) := by
  simpa [cfCount,N,q,Nat.add_assoc] using scaled_choose 2 (h+(4+h)) h (by decide)

theorem scaled_product (s h r u v : ℕ) (hr : r ≤ h) :
    scaled h s (u*v) = (h.choose r : ℝ) * scaled r s u * scaled (h-r) s v := by
  have hf : (h.factorial:ℝ) =
      (h.choose r:ℝ) * r.factorial * (h-r).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hr).symm
  have he : (s:ℝ)^h = (s:ℝ)^r * (s:ℝ)^(h-r) := by
    rw [←pow_add,Nat.add_sub_of_le hr]
  rw [scaled,scaled,scaled,hf,he,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem scaled_term (h r : ℕ) (hr : r ≤ h) :
    Tendsto (fun s => scaled h s (term s h r)) atTop
      (𝓝 ((h.choose r:ℝ) * 2^(h-r))) := by
  have he (s : ℕ) : N s h + h - 2*r = 2*s+(2*(h-r)+4) := by
    unfold N q
    omega
  have ht := ((tendsto_const_nhds (x := (h.choose r:ℝ))).mul (scaled_symCount r)).mul
    (scaled_choose 2 (2*(h-r)+4) (h-r) (by decide))
  simp only [term,scaled_product _ _ _ _ _ hr,he]
  simpa using ht

theorem scaled_count (h : ℕ) :
    Tendsto (fun s => scaled h s (count s h)) atTop (𝓝 (3^h)) := by
  have he : ∑ r ∈ Finset.range (h+1), ((h.choose r:ℝ) * 2^(h-r)) = 3^h := by
    simpa [show (1:ℝ)+2 = 3 by norm_num,mul_comm] using (add_pow (1:ℝ) 2 h).symm
  rw [← he]
  have hs (s) : scaled h s (count s h) =
      ∑ r ∈ Finset.range (h+1), scaled h s (term s h r) := by
    simp only [count,scaled,Nat.cast_sum,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  simp_rw [hs]
  exact tendsto_finset_sum _ fun r hr => scaled_term h r
    (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

end FQHEResearch.ManyHoles
