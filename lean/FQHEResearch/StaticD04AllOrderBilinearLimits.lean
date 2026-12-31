import FQHEResearch.StaticD04AllOrderInternalConstantOverlap
import FQHEResearch.StaticD05ActualInternalBilinear

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 StaticD07 MvPolynomial Filter Topology
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem all_contact_bilinear_sum_left {T : Type*} (S : Finset T) (p : ℕ)
    (i j : Fin s) (F : T → Wave s) (G : Wave s) :
    allContactBilinear p i j (∑ t ∈ S,F t) G =
      ∑ t ∈ S,allContactBilinear p i j (F t) G := by
  unfold allContactBilinear
  simp only [map_sum,sum_inner,Complex.re_sum]
  exact Finset.sum_comm

theorem all_contact_bilinear_sum_right {T : Type*} (S : Finset T) (p : ℕ)
    (i j : Fin s) (F : Wave s) (G : T → Wave s) :
    allContactBilinear p i j F (∑ t ∈ S,G t) =
      ∑ t ∈ S,allContactBilinear p i j F (G t) := by
  unfold allContactBilinear
  simp only [map_sum,inner_sum,Complex.re_sum]
  exact Finset.sum_comm

theorem all_contact_sum_gram {T : Type*} (S : Finset T)
    {p : ℕ} {i j : Fin s}  (hne : i ≠ j) (F : T → Wave s) :
    contact i j p (∑ t ∈ S,F t) =
      ∑ t ∈ S,∑ u ∈ S,allContactBilinear p i j (F t) (F u) := by
  rw [← all_contact_bilinear_self hne,all_contact_bilinear_sum_left]
  simp_rw [all_contact_bilinear_sum_right]


theorem all_contact_bilinear_bound {p : ℕ} {i j : Fin s}
    (hne : i ≠ j) (F G : Wave s) :
    |allContactBilinear p i j F G| ≤ Real.sqrt (contact i j p F*contact i j p G) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (mul_nonneg (contact_nonneg (p:=p) i j F) (contact_nonneg (p:=p) i j G))]
  exact all_contact_bilinear_bound_sq hne p F G

theorem all_contact_bilinear_vanish_left {p : ℕ} {i j : Fin s}
     (hne : i ≠ j) (F G : ℕ → Wave s) {e : ℝ}
    (hF : Tendsto (fun n => contact i j p (F n)) atTop (𝓝 0))
    (hG : Tendsto (fun n => contact i j p (G n)) atTop (𝓝 e)) :
    Tendsto (fun n => allContactBilinear p i j (F n) (G n)) atTop (𝓝 0) := by
  have h := (hF.mul hG).sqrt
  rw [zero_mul,Real.sqrt_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_const_nhds.squeeze' h
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs]
  exact all_contact_bilinear_bound hne (F n) (G n)

theorem all_internal_bilinear_decay {p M : ℕ} {i j : Fin s}
     (hne : i ≠ j)
    {u v : StaticD04.Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (hui : u i=u j) (hvi : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b, lower u (F b)=0) (hG₀ : ∀ b, lower v (G b)=0) :
    Tendsto (fun n : ℕ => allContactBilinear p i j (factorWave (normalizedAxisPower u n) F)
      (factorWave (normalizedAxisPower v n) G)) atTop (𝓝 0) := by
  obtain ⟨m,hm,hr⟩ := ((eventually_ge_atTop (M+s)).and
    ((etaRatio_limit (2/3:ℝ) (M+s)).eventually_lt_const
      (by norm_num : (2/3:ℝ)<1))).exists
  have hη := (eta_tail (by norm_num : (0:ℝ)≤2/3) hm hr).2
  have ht := hη.mul_const (∑ a : Pattern s × (Order p × Fin 3),
    ‖allWeightedRow p i j a F‖*‖allWeightedRow p i j a G‖)
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (M+s)] with n hn
  rw [Real.norm_eq_abs]
  exact all_internal_bilinear_bound hne hn hu hv hui hvi hρ hF hG hF₀ hG₀


end
end FQHEResearch.StaticD05
