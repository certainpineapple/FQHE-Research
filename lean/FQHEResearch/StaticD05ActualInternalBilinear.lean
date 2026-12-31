import FQHEResearch.StaticD05ActualInternalRowOverlap
import FQHEResearch.StaticD07Decay

/-! The actual off-diagonal contact of two different high separation
packets tends to zero when both packets are internal on that edge.
The hypothesis concerns fixed, explicitly chosen vacuum lifts. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter Topology
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

private theorem weighted_internal_norm {i j : Fin s} (hne : i ≠ j) {v : Axis s}
    (hunit : dot v v=1) (hv : v i=v j) (p n : ℕ) (G : Wave s)
    (hG : ∀ b, lower v (G b)=0) (a : Pattern s × Fin 4) :
    ‖weightedPairRow p i j (factorWave (normalizedAxisPower v n) G) a‖ =
      ‖weightedPairRow p i j G a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weighted_pair_row_norm_sq,weighted_pair_row_norm_sq]
  simp only [actual_internal_row_norm_sq hne hunit hv p n G hG]

private theorem weighted_internal_overlap {p M n : ℕ} {i j : Fin s}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) (hn : M+s+2≤n)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (hui : u i=u j) (hvi : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b, lower u (F b)=0) (hG₀ : ∀ b, lower v (G b)=0)
    (a : Pattern s × Fin 4) :
    ‖⟪weightedPairRow p i j (factorWave (normalizedAxisPower u n) F) a,
      weightedPairRow p i j (factorWave (normalizedAxisPower v n) G) a⟫_ℂ‖ ≤
      eta (2/3:ℝ) (M+s+2) n *
        (‖weightedPairRow p i j (factorWave (normalizedAxisPower u n) F) a‖ *
         ‖weightedPairRow p i j (factorWave (normalizedAxisPower v n) G) a‖) := by
  by_cases h : a.1 i=false ∧ a.1 j=false
  · simp only [weightedPairRow,if_pos h,C_mul']
    exact actual_scaled_inner_bound
      (f := actualPairRow p i j (factorWave (normalizedAxisPower u n) F) a.1 a.2)
      (g := actualPairRow p i j (factorWave (normalizedAxisPower v n) G) a.1 a.2)
      (ε := eta (2/3:ℝ) (M+s+2) n)
      (actual_internal_row_overlap hp hne hn hu hv hui hvi hρ hF hG hF₀ hG₀
        a.1 h.1 h.2 a.2) _ _
  · simp [weightedPairRow,h]

theorem actual_internal_bilinear_bound {p M n : ℕ} {i j : Fin s}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) (hn : M+s+2≤n)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (hui : u i=u j) (hvi : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b, lower u (F b)=0) (hG₀ : ∀ b, lower v (G b)=0) :
    |actualContactBilinear p i j (factorWave (normalizedAxisPower u n) F)
      (factorWave (normalizedAxisPower v n) G)| ≤
      eta (2/3:ℝ) (M+s+2) n *
        ∑ a : Pattern s × Fin 4, ‖weightedPairRow p i j F a‖*‖weightedPairRow p i j G a‖ := by
  unfold actualContactBilinear
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (Complex.abs_re_le_norm _).trans ?_
  have h := weighted_internal_overlap hp hne hn hu hv hui hvi hρ hF hG hF₀ hG₀ a
  rwa [weighted_internal_norm hne hu hui p n F hF₀,
    weighted_internal_norm hne hv hvi p n G hG₀] at h

theorem actual_internal_bilinear_decay {p M : ℕ} {i j : Fin s}
    (hp : p=1 ∨ p=2) (hne : i ≠ j)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (hui : u i=u j) (hvi : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b, lower u (F b)=0) (hG₀ : ∀ b, lower v (G b)=0) :
    Tendsto (fun n : ℕ => actualContactBilinear p i j (factorWave (normalizedAxisPower u n) F)
      (factorWave (normalizedAxisPower v n) G)) atTop (𝓝 0) := by
  obtain ⟨m,hm,hr⟩ := ((eventually_ge_atTop (M+s+2)).and
    ((etaRatio_limit (2/3:ℝ) (M+s+2)).eventually_lt_const
      (by norm_num : (2/3:ℝ)<1))).exists
  have hη := (eta_tail (by norm_num : (0:ℝ)≤2/3) hm hr).2
  have ht := hη.mul_const (∑ a : Pattern s × Fin 4,
    ‖weightedPairRow p i j F a‖*‖weightedPairRow p i j G a‖)
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (M+s+2)] with n hn
  rw [Real.norm_eq_abs]
  exact actual_internal_bilinear_bound hp hne hn hu hv hui hvi hρ hF hG hF₀ hG₀

end
end FQHEResearch.StaticD05
