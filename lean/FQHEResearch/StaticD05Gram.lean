import FQHEResearch.StaticD05Overlap

/-! Gram estimates for (D.32) in a Hilbert space. The same proof
will be applied to each separate contact amplitude. -/

namespace FQHEResearch.StaticD05.Four
open scoped ComplexInnerProductSpace
noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ε : ℝ} {v : I → E}

def Separated (ε : ℝ) (v : I → E) : Prop :=
  ∀ i j, i ≠ j → ‖⟪v i,v j⟫‖ ≤ ε * ‖v i‖ * ‖v j‖

def mass (v : I → E) := ∑ i, ‖v i‖^2

omit [InnerProductSpace ℂ E] in
theorem mass_nonneg (v : I → E) : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gram_error (hε : 0 ≤ ε) (h : Separated ε v) :
    |‖∑ i, v i‖^2 - mass v| ≤ Fintype.card I * ε * mass v := by
  classical
  let δ (i j : I) := (⟪v i,v j⟫).re - if j = i then ‖v i‖^2 else 0
  have hδ (i j) : |δ i j| ≤ ε * (‖v i‖^2 + ‖v j‖^2)/2 := by
    by_cases he : j = i
    · subst j
      have hs : (⟪v i,v i⟫).re = ‖v i‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      simp only [δ,if_true,hs,sub_self,abs_zero]
      positivity
    · simp only [δ,if_neg he,sub_zero]
      apply ((Complex.abs_re_le_norm _).trans (h i j (Ne.symm he))).trans
      nlinarith [mul_nonneg hε (sq_nonneg (‖v i‖ - ‖v j‖))]
  have hs : ‖∑ i, v i‖^2 - mass v = ∑ i, ∑ j, δ i j := by
    have hh : (⟪∑ i, v i,∑ i, v i⟫).re = ‖∑ i, v i‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hh,sum_inner]
    simp [δ,inner_sum,Complex.re_sum,Finset.sum_sub_distrib,mass]
  rw [hs]
  calc
    _ ≤ ∑ i, ∑ j, ε * (‖v i‖^2 + ‖v j‖^2)/2 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hδ i j)
    _ = _ := by
      simp only [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul,Finset.card_univ,mass]
      ring

theorem pairing_bound (a b : I → E) :
    (∑ i, (⟪a i,b i⟫).re)^2 ≤ mass a * mass b := by
  have hh : |∑ i, (⟪a i,b i⟫).re| ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖))

end
end FQHEResearch.StaticD05.Four
