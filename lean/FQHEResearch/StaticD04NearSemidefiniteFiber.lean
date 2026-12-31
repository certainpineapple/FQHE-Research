import FQHEResearch.StaticD04AllOrderContactSeminorm

/-! Near-fiber lower bound for a positive semidefinite form.
Unlike compact-sublevel arguments it does not assert strict
positivity on the whole excited lift space. A finite-dimensional
linear section corrects the small discrepancy in the fixed datum. -/
namespace FQHEResearch.StaticD05
open Metric
noncomputable section

theorem near_semidefinite_fiber {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : E→ₗ[ℂ] W) (q : E→ℝ) (hq : Continuous q)
    (hn : ∀ y,0≤q y) (hz : q 0=0)
    (ht : ∀ y z,Real.sqrt (q (y+z))≤Real.sqrt (q y)+Real.sqrt (q z))
    (x : W) (hx : x∈(LinearMap.range L)) {m : ℝ} (hm : ∀ y,L y=x → m≤q y)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ y : E,‖L y-x‖<δ → m-ε<q y := by
  by_cases h : 0≤m-ε
  · let η : ℝ := (Real.sqrt m-Real.sqrt (m-ε))/2
    have hmε : m-ε<m := by linarith
    have hη : 0<η := by dsimp [η]; linarith [Real.sqrt_lt_sqrt h hmε]
    obtain ⟨S,hS⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    have hScont : Continuous S := S.continuous_of_finiteDimensional
    have hc : Continuous (fun d : (LinearMap.range L)=> Real.sqrt (q (S d))) :=
      Real.continuous_sqrt.comp (hq.comp hScont)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hc.continuousAt η hη
    refine ⟨δ,hδ,fun y hy=>?_⟩
    let d : (LinearMap.range L) := ⟨x-L y,(LinearMap.range L).sub_mem hx ⟨y,rfl⟩⟩
    have hd : dist d 0<δ := by
      rw [dist_zero_right]
      change ‖x-L y‖<δ
      rwa [norm_sub_rev]
    have hqD : Real.sqrt (q (S d))<η := by
      have H := hδ' hd
      simpa only [dist_eq_norm,map_zero,hz,Real.sqrt_zero,sub_zero,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using H
    have hsection : L (S d)=x-L y := by
      have H := DFunLike.congr_fun hS d
      exact congrArg Subtype.val H
    have hfix : L (y+S d)=x := by rw [map_add,hsection]; abel
    have hmin := Real.sqrt_le_sqrt (hm (y+S d) hfix)
    by_contra! hle
    have hy' := Real.sqrt_le_sqrt hle
    dsimp [η] at hqD
    linarith [ht y (S d),Real.sqrt_lt_sqrt h hmε]
  · exact ⟨1,one_pos,fun y _=>(lt_of_not_ge h).trans_le (hn y)⟩

end
end FQHEResearch.StaticD05
