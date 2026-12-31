import FQHEResearch.StaticD06Tail

/-! Positive blocks and singular endpoint in (D.43). -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

theorem single_strict {p j : ℕ} (hj : j+2 ≤ p-1) : Strict (single p j) := by
  intro x hx
  rw [single_eq, if_pos hj]
  apply mul_pos (by positivity)
  apply add_pos_of_pos_of_nonneg _ (by split <;> positivity)
  by_cases h₂ : x 2 = 0
  · rw [h₂]
    by_cases h₁ : x 1 = 0
    · have h₀ : x 0 ≠ 0 := by
        intro h
        apply hx
        funext i
        fin_cases i <;> assumption
      simpa [h₁] using sq_pos_of_ne_zero h₀
    · simp only [mul_zero, sub_zero]
      positivity
  · positivity

theorem endpoint {p j : ℕ} (hj : ¬ j+2 ≤ p-1) :
    ∃ y ∈ oneLow, single p j y = 0 := by
  refine ⟨lift j 1 0, rfl, ?_⟩
  rw [single_eq, if_neg hj, if_neg (show ¬ j+4 ≤ p-1 by omega)]
  simp [lift, show (j+1:ℝ) ≠ 0 by positivity]

def flip (x : ProductAmplitude) : ProductAmplitude := fun i l => x l i

theorem coupled_flip (p j k : ℕ) (x : ProductAmplitude) :
    coupled p k j (flip x) = coupled p j k x := by
  unfold coupled joint flip
  rw [add_comm]

theorem together_swap (p j k : ℕ) : together p k j = together p j k := by
  have he : coupled p k j '' twoLow = coupled p j k '' twoLow := by
    ext y
    constructor <;> rintro ⟨x,hx,rfl⟩
    · exact ⟨flip x,hx,coupled_flip p k j x⟩
    · exact ⟨flip x,hx,coupled_flip p j k x⟩
  unfold together minimum
  rw [he,mul_comm]

theorem excess_swap (p j k : ℕ) : excess p k j = excess p j k := by
  unfold excess
  rw [together_swap]
  ring

theorem joint_attained (p j k : ℕ) :
    ∃ z ∈ twoLow, minimum (coupled p j k) twoLow = coupled p j k z := by
  have hn : twoLow.Nonempty := ⟨tensor bare bare,one_mul _⟩
  have hc : IsClosed twoLow :=
    isClosed_eq ((continuous_apply 0).comp (continuous_apply 0)) continuous_const
  by_cases hj : j+2 ≤ p-1
  · exact attained (coupled_form p j k) (joint_strict (single_form p j)
      (single_strict hj) (single_form p k) (w_pos j) (w_pos k)) hc hn
  by_cases hk : k+2 ≤ p-1
  · apply attained (coupled_form p j k) _ hc hn
    intro x hx
    rw [← coupled_flip p j k]
    exact joint_strict (single_form p k) (single_strict hk) (single_form p j)
      (w_pos k) (w_pos j) _ (fun h => hx (congrArg flip h))
  obtain ⟨x,hx,he⟩ := endpoint hj
  obtain ⟨y,hy,hf⟩ := endpoint hk
  have ht : tensor x y ∈ twoLow := by
    change x 0 * y 0 = 1
    rw [show x 0 = 1 from hx,show y 0 = 1 from hy,one_mul]
  refine ⟨_,ht,minimum_eq ht fun z _ => ?_⟩
  rw [coupled, joint_tensor (single_form p j) (single_form p k), he, hf, mul_zero,
    mul_zero, zero_add]
  exact (coupled_form p j k).nonneg _

end
end FQHEResearch.StaticD06
