import FQHEResearch.StaticD04AllOrderSharpOverlap
import FQHEResearch.StaticD05ActualInternalContact
import FQHEResearch.StaticD05ActualInternalRowOverlap

/-! Exact all-p internal energy and sharp normalized pair-overlap
bound on every fixed physical lift. D=M+s (not M+s+2). -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter Topology
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem all_internal_jet_norm {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hu : dot v v=1) (hv : v i=v j) (a c n : ℕ)
    (F : Wave s) (hF : ∀ b,lower v (F b)=0) (b : Pattern s) (r : Fin 3) :
    ‖allJetRow i j a c b r (factorWave (normalizedAxisPower v n) F)‖ =
      ‖allJetRow i j a c b r F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [all_internal_jet_factor hne hv]
  exact normalized_axis_vacuum_norm_sq ((pair_axis_image_dot hne v).trans hu)
    (all_internal_jet_vacuum hne hv a c F hF b r) n

theorem all_internal_weighted_norm {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hu : dot v v=1) (hv : v i=v j) (p n : ℕ)
    (F : Wave s) (hF : ∀ b,lower v (F b)=0)
    (a : Pattern s × (StaticD01.Order p × Fin 3)) :
    ‖allWeightedRow p i j a (factorWave (normalizedAxisPower v n) F)‖ =
      ‖allWeightedRow p i j a F‖ := by
  unfold allWeightedRow
  split_ifs
  · simp only [LinearMap.smul_apply,norm_smul,all_internal_jet_norm hne hu hv _ _ n F hF]
  · simp

theorem all_internal_contact_constant {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hu : dot v v=1) (hv : v i=v j) (p n : ℕ)
    (F : Wave s) (hF : ∀ b,lower v (F b)=0) :
    contact i j p (factorWave (normalizedAxisPower v n) F)=contact i j p F := by
  rw [all_contact_mass hne,all_contact_mass hne]
  simp only [Four.mass,all_internal_weighted_norm hne hu hv p n F hF]

theorem all_weighted_internal_overlap {p M n : ℕ} {i j : Fin s}
    (hne : i≠j) (hn : M+s≤n)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (hui : u i=u j) (hvi : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b,lower u (F b)=0) (hG₀ : ∀ b,lower v (G b)=0)
    (a : Pattern s × (StaticD01.Order p × Fin 3)) :
    ‖⟪allWeightedRow p i j a (factorWave (normalizedAxisPower u n) F),
      allWeightedRow p i j a (factorWave (normalizedAxisPower v n) G)⟫_ℂ‖≤
      eta (2/3:ℝ) (M+s) n *
      (‖allWeightedRow p i j a (factorWave (normalizedAxisPower u n) F)‖*
       ‖allWeightedRow p i j a (factorWave (normalizedAxisPower v n) G)‖) := by
  unfold allWeightedRow
  split_ifs with h
  · simp only [LinearMap.smul_apply]
    exact actual_scaled_inner_bound (f:=allJetRow i j a.2.1.val.1.val a.2.1.val.2.val a.1 a.2.2
        (factorWave (normalizedAxisPower u n) F))
      (g:=allJetRow i j a.2.1.val.1.val a.2.1.val.2.val a.1 a.2.2
        (factorWave (normalizedAxisPower v n) G))
      (ε:=eta (2/3:ℝ) (M+s) n)
      (all_internal_jet_overlap hne hn hu hv hui hvi hρ hF hG hF₀ hG₀
        _ _ a.1 h.1 h.2.1 a.2.2) _ _
  · simp

theorem all_internal_bilinear_bound {p M n : ℕ} {i j : Fin s}
    (hne : i≠j) (hn : M+s≤n)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (hui : u i=u j) (hvi : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b,lower u (F b)=0) (hG₀ : ∀ b,lower v (G b)=0) :
    |allContactBilinear p i j (factorWave (normalizedAxisPower u n) F)
      (factorWave (normalizedAxisPower v n) G)| ≤
      eta (2/3:ℝ) (M+s) n *
        ∑ a : Pattern s × (StaticD01.Order p × Fin 3),
          ‖allWeightedRow p i j a F‖*‖allWeightedRow p i j a G‖ := by
  unfold allContactBilinear
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _=>(Complex.abs_re_le_norm _).trans ?_
  have H := all_weighted_internal_overlap hne hn hu hv hui hvi hρ
    hF hG hF₀ hG₀ (p:=p) a
  rwa [all_internal_weighted_norm hne hu hui p n F hF₀,
    all_internal_weighted_norm hne hv hvi p n G hG₀] at H

end
end FQHEResearch.StaticD05
