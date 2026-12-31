import FQHEResearch.StaticD05Gram

/-! Two inequalities on the same family of subspaces. For the reverse
estimate it suffices that x lies in their algebraic sum. -/

namespace FQHEResearch.StaticD05.Four
open scoped ComplexInnerProductSpace
noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ε : ℝ} {v w : I → E} {x : E}

theorem analysis_bound (hε : 0 ≤ ε) (h : Separated ε v)
    (hp : ∀ i, ⟪v i,x⟫ = ⟪v i,v i⟫) :
    mass v ≤ (1 + Fintype.card I * ε) * ‖x‖^2 := by
  have hh : (⟪∑ i, v i,x⟫).re = mass v := by
    rw [sum_inner,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have ht := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (∑ i, v i) x)
  rw [hh,abs_of_nonneg (mass_nonneg _)] at ht
  have hs := pow_le_pow_left₀ (mass_nonneg _) ht 2
  rw [mul_pow] at hs
  have hg : ‖∑ i, v i‖^2 ≤ (1 + Fintype.card I * ε) * mass v := by
    linarith only [(abs_le.mp (gram_error hε h)).2]
  rcases (mass_nonneg v).eq_or_lt with he | he
  · rw [← he]; positivity
  apply le_of_mul_le_mul_left _ he
  nlinarith only [hs.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg ‖x‖))]

theorem synthesis_bound (hε : 0 ≤ ε) (h : Separated ε v) (hx : ∑ i, v i = x)
    (hp : ∀ i, ⟪v i,x⟫ = ⟪v i,w i⟫) :
    (1 - Fintype.card I * ε) * ‖x‖^2 ≤ mass w := by
  have hh : (∑ i, (⟪v i,w i⟫).re) = ‖x‖^2 := by
    simp_rw [← hp]
    rw [← Complex.re_sum,← sum_inner,hx]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hs := pairing_bound v w
  rw [hh] at hs
  have hg : (1 - Fintype.card I * ε) * mass v ≤ ‖x‖^2 := by
    rw [← hx]
    linarith only [(abs_le.mp (gram_error hε h)).1]
  rcases (mass_nonneg v).eq_or_lt with he | he
  · rw [← he,zero_mul] at hs
    have hz : ‖x‖^2 = 0 := by nlinarith
    rw [hz,mul_zero]
    exact mass_nonneg _
  apply le_of_mul_le_mul_left _ he
  nlinarith only [(mul_le_mul_of_nonneg_right hg (sq_nonneg ‖x‖)).trans
    (by rw [← sq]; exact hs : ‖x‖^2 * ‖x‖^2 ≤ mass v * mass w)]

theorem gram_injective (hε : 0 ≤ ε) (h : Separated ε v)
    (hs : Fintype.card I * ε < 1) (hz : ∑ i, v i = 0) : ∀ i, v i = 0 := by
  have hg := (abs_le.mp (gram_error hε h)).1
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hg
  have hm : mass v = 0 := by nlinarith [mass_nonneg v]
  unfold mass at hm
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp hm

end
end FQHEResearch.StaticD05.Four
