import FQHEResearch.StaticD06Spin
import FQHEResearch.StaticD06Local

/-! Exact minima of the complex matrices, before spectator completion. -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

abbrev C9 := I → C3
def transpose (x : C9) : C9 := fun i a => x a i
def side (p j k : ℕ) (z : C9) :=
  ∑ i, G k i * jetComplex p j (fun a => z a i)

theorem jetComplex_nonneg (p j : ℕ) (x : C3) : 0 ≤ jetComplex p j x := by
  unfold jetComplex
  rw [jet_active,jet_active]
  exact add_nonneg (mul_nonneg (div_nonneg (scale_pos p).le (fact_pos j).le)
    ((active_form p j).nonneg _)) (mul_nonneg (div_nonneg (scale_pos p).le (fact_pos j).le)
    ((active_form p j).nonneg _))

theorem jetComplex_zero (p j : ℕ) : jetComplex p j 0 = 0 := by
  rcases lt_or_ge j p with h|h
  · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (oscillatorWeight_pos 1 j).ne' :
      (oscillatorWeight 1 j : ℝ) ≠ 0)
    rw [jetComplex_formula h]
    simp [complexCost]
  · rw [jetComplex,pair_cutoff h,pair_cutoff h,zero_add]

theorem side_bound (p j k : ℕ) (x : C9) :
    pairMinimum p j (x 0 0) ≤ side p j k x := by
  let v : C3 := fun a => x a 0
  have h : pairMinimum p j (x 0 0) ≤ jetComplex p j v := by
    rw [pairMinimum]
    change _ ≤ extend (jetEnergy p j) (reVec v,imVec v)
    exact minimum_le (q := extend (jetEnergy p j))
      (fun y _ => by
        rw [extend,jet_active,jet_active,← mul_add]
        exact mul_nonneg (div_nonneg (scale_pos p).le (fact_pos j).le)
          (add_nonneg ((active_form p j).nonneg _) ((active_form p j).nonneg _)))
      (show (reVec v, imVec v) ∈ fiber (fun y : Amplitude => y 0) (x 0 0) from ⟨rfl,rfl⟩)
  have hg (i : I) : 0 ≤ G k i := by fin_cases i <;> simp [G,metric] <;> positivity
  have ht := Finset.single_le_sum (f := fun i => G k i * jetComplex p j (fun a => x a i))
    (fun i _ => mul_nonneg (hg i) (jetComplex_nonneg _ _ _)) (Finset.mem_univ (0:I))
  dsimp only at ht
  rw [show G k 0 = 1 by simp [G,metric],one_mul] at ht
  exact h.trans ht

def column (v : C3) : C9 := fun a i => if i = 0 then v a else 0

theorem side_column (p j k : ℕ) (v : C3) : side p j k (column v) = jetComplex p j v := by
  unfold side
  rw [Finset.sum_eq_single_of_mem (0:I) (Finset.mem_univ _)]
  · simp [G,metric,column]
  · intro i _ hi
    rw [show (fun a => column v a i) = 0 from funext fun a => if_neg hi,
      jetComplex_zero,mul_zero]

theorem side_min (p j k : ℕ) (z : ℂ) :
    ∃ x : C9, x 0 0 = z ∧ side p j k x = pairMinimum p j z := by
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he,_⟩ := complex_lift (read := fun y : Amplitude => y 0)
    (active_form p j) (fun _ _ => rfl) (active_attained p j) z
  let v : C3 := fun i => ⟨a i,b i⟩
  refine ⟨column v, Complex.ext ha hb,?_⟩
  rw [side_column,pairMinimum_eq,oneLow,← he,jetComplex,jet_active,jet_active,← mul_add]
  rfl

end
end FQHEResearch.StaticD06
