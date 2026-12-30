import FQHEResearch.LaughlinE05Reflect

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def pairOp (L K : ℕ) (w : ℕ → ℝ) : Module.Dual ℝ (State 2 L) :=
  ∑ j ∈ range (K+1), if K-j < j ∧ j ≤ L then
    w j • test (orbitalTest L (exTwo (K-j) j)) else 0

theorem pairOp_wave (L K : ℕ) (w : ℕ → ℝ) (hk : K ≤ L+1)
    (hw : ∀ j ≤ K, L < j → w j = 0) (q : Sym 2) :
    pairOp L K w (wave L (show 5+1=2*3 by decide) q) =
      halfTwo K w (delta 2 ^ 5 * q.val) := by
  classical
  simp only [pairOp,halfTwo,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ K := by have := mem_range.mp hj; omega
  by_cases h : K-j < j
  · by_cases hl : j ≤ L
    · have hf : Fits L (exTwo (K-j) j) := by
        intro i
        fin_cases i
        · change exTwo (K-j) j 0 ≤ L
          rw [exTwo_zero]
          omega
        · change exTwo (K-j) j 1 ≤ L
          rw [exTwo_one]
          exact hl
      rw [if_pos ⟨h,hl⟩,if_pos h,LinearMap.smul_apply,test_apply,
        wave_coeff _ _ hf]
      rfl
    · rw [if_neg (by tauto),if_pos h,hw j hj' (by omega)]
      simp
  · rw [if_neg (by tauto),if_neg h]
    rfl

theorem pairOp_linear (L K : ℕ) (w v : ℕ → ℝ) (c : ℝ) :
    pairOp L K (fun j => w j - c*v j) = pairOp L K w - c • pairOp L K v := by
  classical
  unfold pairOp
  rw [smul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : K-j < j ∧ j ≤ L
  · simp only [if_pos h]
    ext x
    simp [sub_mul,mul_assoc]
  · simp [h]

def weightTwo (K s j : ℕ) : ℝ := ((2:ℝ)*j-K)^s

theorem pairOp_kills (L K s : ℕ) (hk : K ≤ L) (hs : s = 1 ∨ s = 3)
    (q : Sym 2) : pairOp L K (weightTwo K s) (wave L (show 5+1=2*3 by decide) q) = 0 := by
  have ha : Alternates (delta 2 ^ 5 * q.val) :=
    delta_alternates (show 5+1=2*3 by decide) q
  rw [pairOp_wave L K _ (by omega) (by intro j hj hl; omega),
    ← mul_eq_zero_iff_left (by norm_num : (2:ℝ) ≠ 0)]
  change 2 * halfTwo K (fun j => ((2:ℝ)*j-K)^s) _ = 0
  rw [← moment_half K s hs ha,moment_delta K s hs]

end
end FQHEResearch.LaughlinE05
