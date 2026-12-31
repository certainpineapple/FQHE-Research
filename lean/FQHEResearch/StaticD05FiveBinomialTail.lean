import FQHEResearch.StaticD07Decay

/-! Elementary envelope for the exact binomial occupation tail of a
3+2 separation axis crossing a pair: sigma=5/12, b=7/12. -/
namespace FQHEResearch.StaticD05
open Filter Topology
noncomputable section

def fiveBinomialTail (L n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (L+1), (n.choose k:ℝ)*(5/12 : ℝ)^k*(7/12 : ℝ)^(n-k)

theorem five_binomial_tail_bound (L n : ℕ) :
    fiveBinomialTail L n ≤ (L+1:ℝ)*((n:ℝ)+1)^L*(7/12 : ℝ)^(n-L) := by
  unfold fiveBinomialTail
  calc
    _ ≤ ∑ k ∈ Finset.range (L+1), ((n:ℝ)+1)^L*(7/12 : ℝ)^(n-L) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkl : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (n.choose k:ℝ) ≤ ((n:ℝ)+1)^L := by
        calc
          _ ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
          _ ≤ ((n:ℝ)+1)^k := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
          _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkl
      have hsig : (5/12 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb : (7/12 : ℝ)^(n-k) ≤ (7/12 : ℝ)^(n-L) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hkl n)
      calc
        _ ≤ (n.choose k:ℝ)*(7/12 : ℝ)^(n-k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (Nat.cast_nonneg _) hsig) (by positivity)
        _ ≤ _ := mul_le_mul hchoose hb (by positivity) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

end
end FQHEResearch.StaticD05
