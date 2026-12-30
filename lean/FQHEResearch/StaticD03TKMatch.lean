import FQHEResearch.StaticD03TKInput
import FQHEResearch.StaticD03TKCheck

/-! Match the two exact matrices and their diagonal metrics with the
general pole construction. Thus the TK fraction uses precisely the
same inputs, cutoffs, and units as the arbitrary exponent statement. -/

namespace FQHEResearch.StaticD03.TK
open Chart
noncomputable section

theorem repeat_one {s : ℕ} {w : Word s} (hw : Function.Injective w) :
    repetitions w = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨Equiv.refl _,rfl⟩,fun a => ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact hw (congrFun a.property i)

theorem north_metric : A.localBlock.metric 0 = northMass := by
  funext i
  have he : Eligible 1 3 (northWord i) :=
    ⟨north_basis.degree i, fun σ h => (north_basis.separated i i σ h).2⟩
  change metric (northWord i) 0 = (g i : ℝ)
  rw [metric_zero, repeat_one (no_repeat _ he), Nat.cast_one, one_mul,
    Fin.prod_univ_three, metric_north]
  simp [northWord, convertOrb]

theorem south_metric : B.localBlock.metric 0 = southMass := by
  funext i
  have he : Eligible 1 1 (southWord i) :=
    ⟨south_basis.degree i, fun σ h => (south_basis.separated i i σ h).2⟩
  change metric (southWord i) 0 = (h i : ℝ)
  rw [metric_zero, repeat_one (no_repeat _ he), Nat.cast_one, one_mul,
    Fin.prod_univ_two, metric_south]
  simp [southWord, convertOrb]

theorem matching : TKData A.localBlock B.localBlock :=
  ⟨north_low, south_low, rfl, rfl, north_metric, south_metric,
    north_realization, south_realization⟩

theorem exact_difference :
    Chart.difference A B = 54130344250743 / 935358180945625 := plane_tk matching

end
end FQHEResearch.StaticD03.TK