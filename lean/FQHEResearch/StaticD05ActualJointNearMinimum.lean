import FQHEResearch.StaticD05ActualJointUniformGap

/-! Uniform stability of a genuine strict finite-dimensional local
minimum under small perturbations of the lowest polynomial.
Compact sublevels avoid assuming a bound on arbitrary lifts. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 Metric
noncomputable section

private theorem near_fiber_minimum_generic {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W]
    {q : E→ℝ} (hq : Form q) (hs : Strict q)
    {L : E→W} (hL : Continuous L) (x : W)
    {m : ℝ} (hm : ∀ y : E,L y=x → m≤q y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ y : E, ‖L y-x‖<δ → m-ε<q y := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨c,hc,hbound⟩ := coercive hq hs
  let B : Set E := {y | q y≤m-ε}
  have hcB : IsClosed B := isClosed_le hq.cont continuous_const
  let R : ℝ := (m-ε)/c+1
  have hsub : B⊆closedBall (0:E) R := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    have h : ‖y‖^2≤(m-ε)/c := (le_div_iff₀' hc).mpr ((hbound y).trans hy)
    unfold R
    nlinarith [sq_nonneg (‖y‖-1)]
  have hcompact : IsCompact B := (isCompact_closedBall (0:E) R).of_isClosed_subset hcB hsub
  by_cases hn : B.Nonempty
  · have hcont : Continuous (fun y:E=>‖L y-x‖) := (hL.sub continuous_const).norm
    obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hn hcont.continuousOn
    have hpos : 0<‖L z-x‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hz' := hm z (sub_eq_zero.mp he)
      exact (not_lt_of_ge hz') (lt_of_le_of_lt hz (sub_lt_self m hε))
    refine ⟨‖L z-x‖,hpos,fun y hy=>?_⟩
    by_contra! hle
    exact (not_lt_of_ge (hmin hle)) hy
  · refine ⟨1,one_pos,fun y hy=>?_⟩
    by_contra! hle
    exact hn ⟨y,hle⟩

private theorem near_submodule_minimum_generic {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (S : Submodule ℂ E)
    (L : E→ₗ[ℂ] W) (q : S→ℝ) (hq : Form q) (hs : Strict q)
    (x : W) {m : ℝ} (hm : ∀ y : S,L y.val=x → m≤q y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ y : S, ‖L y.val-x‖<δ → m-ε<q y := by
  letI : FiniteDimensional ℝ S := FiniteDimensional.trans ℝ ℂ _
  exact near_fiber_minimum_generic hq hs (L.comp S.subtype).continuous_of_finiteDimensional x hm hε

theorem actual_joint_near_minimum {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (x : P 5) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ y : actualJointSpace p r,
      ‖y.val.val (fun _=>false)-x‖<δ →
      minimum (jointActualEnergy p r) (actualJointFixed p r x)-ε < jointActualEnergy p r y := by
  let L := (LinearMap.proj (fun _ : Fin 5=>false)).comp (actualWaveDegreeSpace 5 (4*(p-1))).subtype
  have hm (y : actualJointSpace p r) (hy : L y.val=x) :
      minimum (jointActualEnergy p r) (actualJointFixed p r x)≤jointActualEnergy p r y :=
    minimum_le (fun F _=>(joint_actual_form hp r).nonneg F) hy
  exact near_submodule_minimum_generic (actualJointSpace p r) L (jointActualEnergy p r)
    (joint_actual_form hp r) (fun F hF=>joint_actual_strict hp F hF) x hm hε

end
end FQHEResearch.StaticD05
