import FQHEResearch.StaticD05ActualJointNorthForm
import FQHEResearch.StaticD05NearProductJointEnergy

/-! Near canonical input lower bound for the north contact alone.
The coercive north form forbids arbitrary excited lifts from
defeating the exact trimer lower bound under a small input error. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial Metric
open scoped StaticD04
noncomputable section

private theorem north_near_submodule {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (S : Submodule ℂ E) (L : E→ₗ[ℂ] W) (q : S→ℝ)
    (hq : Form q) (hs : Strict q) (x : W) (m : ℝ)
    (hm : ∀ y : S,L y.val=x → m≤q y) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ y : S, ‖L y.val-x‖<δ → m-ε<q y := by
  letI : FiniteDimensional ℝ S := FiniteDimensional.trans ℝ ℂ _
  letI : ProperSpace S := FiniteDimensional.proper ℝ S
  obtain ⟨c,hc,hbound⟩ := coercive hq hs
  let B : Set S := {y | q y≤m-ε}
  have hB : IsClosed B := isClosed_le hq.cont continuous_const
  let R := (m-ε)/c+1
  have hsub : B⊆closedBall (0:S) R := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    have ht : ‖y‖^2≤(m-ε)/c := (le_div_iff₀' hc).mpr ((hbound y).trans hy)
    unfold R
    nlinarith [sq_nonneg (‖y‖-1)]
  have hcB : IsCompact B := (isCompact_closedBall (0:S) R).of_isClosed_subset hB hsub
  let K := L.comp S.subtype
  have hK : Continuous K := K.continuous_of_finiteDimensional
  have hclosed : IsClosed (K '' B) := (hcB.image hK).isClosed
  have hx : x ∈ (K '' B)ᶜ := by
    rintro ⟨y,hy,he⟩
    exact (not_lt_of_ge (hm y he)) (lt_of_le_of_lt hy (sub_lt_self m hε))
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
  refine ⟨δ,hδ,fun y hy=>?_⟩
  by_contra! hle
  have hmem : K y ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm]
    exact hy
  exact (hball hmem) ⟨y,hle,rfl⟩


theorem actual_joint_north_near {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ y : actualJointSpace p r,
      ‖y.val.val (fun _=>false)-jointLocalInput p r‖<δ →
      trimer p (3*(p-1)) (normalizedTriple (p-1))-ε < jointNorthEnergy p r y.val.val := by
  let L := (LinearMap.proj (fun _ : Fin 5=>false)).comp (actualWaveDegreeSpace 5 (4*(p-1))).subtype
  exact north_near_submodule (actualJointSpace p r) L (jointActualNorthEnergy p r)
    (joint_actual_north_form hp r) (joint_actual_north_form_strict hp r)
    (jointLocalInput p r) _ (fun F hF=>joint_actual_north_lower hp hF) hε

theorem near_product_north_energy_lower {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (u : Axis 3) (v : Axis 2)
    (hu : dot u u=1) (hv : dot v v=1) (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ F : Wave 5, Degree (4*(p-1)) F →
      ‖F (fun _=>false)-jointLocalInput p r‖<δ →
      trimer p (3*(p-1)) (normalizedTriple (p-1))-ε < jointNorthEnergy p r F := by
  obtain ⟨δ,hδ,hnear⟩ := actual_joint_north_near hp r hε
  refine ⟨δ,hδ,fun F hF hclose=>?_⟩
  obtain ⟨G,hG⟩ := joint_five_project_admissible p r u v hu hv hcu hcv hF
  have hdist : ‖G.val.val (fun _=>false)-jointLocalInput p r‖<δ := by
    rw [hG]
    exact lt_of_le_of_lt (joint_five_project_lowest_dist_le p r u v hu hv hcu hcv F) hclose
  have hn := hnear G hdist
  rw [hG] at hn
  exact hn.trans_le (joint_five_project_energy_le hp r u v hu hv hcu hcv hF).1

end
end FQHEResearch.StaticD05
