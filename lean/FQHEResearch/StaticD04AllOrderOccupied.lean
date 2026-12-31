import FQHEResearch.StaticD04AllOrderInternalAxis
import FQHEResearch.StaticD05AxisOccupiedContactRow

/-! The actual all-order contact rows commute with the separation
occupation projection for an internal edge only. This is the
all-p, full-lift prerequisite of the D.20 lower bound. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section
variable {s : ℕ}

theorem occupied_hasse_commute {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hv : v i=v j) (n a : ℕ) (f : P s) :
    axisOccupiedProject v n (pairHasseJet i j a f)=
      pairHasseJet i j a (axisOccupiedProject v n f) := by
  induction a generalizing f with
  | zero => simp only [pairHasseJet_zero]
  | succ a ih =>
    have hc : (a.succ:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    apply smul_right_injective _ hc
    change (a.succ:ℂ) • axisOccupiedProjectLinear v n (pairHasseJet i j a.succ f)=_
    rw [← map_smul,pairHasseJet_succ_smul hne]
    change axisOccupiedProject v n (pairHasseJet i j a (pairDiff i j f))=_
    rw [ih,occupied_pair_diff hv]
    change pairHasseJet i j a (pairDiff i j (axisOccupiedProject v n f)) =
      (a.succ:ℂ) • pairHasseJet i j a.succ (axisOccupiedProject v n f)
    rw [pairHasseJet_succ_smul hne]

theorem occupied_all_packets {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hv : v i=v j) (a n : ℕ) (F : Wave s) (b : Pattern s) :
    axisOccupiedProject v n (allCenterGround i j a F b)=
      allCenterGround i j a (occupiedWave v n F) b ∧
    axisOccupiedProject v n (allCenterPlus i j a F b)=
      allCenterPlus i j a (occupiedWave v n F) b ∧
    axisOccupiedProject v n (allCenterDouble i j a F b)=
      allCenterDouble i j a (occupiedWave v n F) b ∧
    axisOccupiedProject v n (allCenterAnti i j a F b)=
      allCenterAnti i j a (occupiedWave v n F) b := by
  have hm : axisOccupiedProject v n (pairMix i j F b)=
      pairMix i j (occupiedWave v n F) b := by
    change axisOccupiedProjectLinear v n _ = _
    rw [pairMix,map_sub]
    rfl
  have hp : axisOccupiedProject v n (pairPlus i j F b)=
      pairPlus i j (occupiedWave v n F) b := by
    change axisOccupiedProjectLinear v n _ = _
    rw [pairPlus,map_add]
    rfl
  have hd : axisOccupiedProject v n (pairDouble i j F b)=
      pairDouble i j (occupiedWave v n F) b := rfl
  have ha : axisOccupiedProject v n (pairAnti i j F b)=
      pairAnti i j (occupiedWave v n F) b := by
    change axisOccupiedProjectLinear v n _ = _
    rw [pairAnti,map_add]
    change axisOccupiedProject v n _ + axisOccupiedProject v n _ = _
    rw [hm,occupied_pair_diff hv,hd]
    rfl
  have hg : axisOccupiedProject v n (pairGround i j F b)=
      pairGround i j (occupiedWave v n F) b := by
    change axisOccupiedProjectLinear v n _ = _
    simp only [pairGround,C_mul',map_sub,map_smul]
    change axisOccupiedProject v n _ - (1/2:ℂ) • axisOccupiedProject v n _ -
      (1/4:ℂ) • axisOccupiedProject v n _ = _
    rw [occupied_pair_diff hv,hm,occupied_pair_diff hv,occupied_pair_diff hv,hd] <;> rfl
  have hdouble (F : Wave s) : allCenterDouble i j a F b=
      pairHasseJet i j a (pairDouble i j F b) := rfl
  simp only [allCenterGround_relative hne,allCenterPlus_relative hne,hdouble,allCenterAnti_relative,
    occupied_hasse_commute hne hv,hg,hp,hd,ha]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem occupied_all_jet_row {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hu : dot v v=1) (hv : v i=v j) (a c n : ℕ) (F : Wave s) (b : Pattern s) (r : Fin 3) :
    axisOccupiedProject (pairAxisImage i j v) n (allJetRow i j a c b r F)=
      allJetRow i j a c b r (occupiedWave v n F) := by
  obtain ⟨hg,hp,hd,ha⟩ := occupied_all_packets hne hv a n F b
  change axisOccupiedProjectLinear (pairAxisImage i j v) n _ = _
  have hl (f : P s) : axisOccupiedProjectLinear (pairAxisImage i j v) n f =
      axisOccupiedProject (pairAxisImage i j v) n f := rfl
  have hz : axisOccupiedProject (pairAxisImage i j v) n (0:P s)=0 :=
    map_zero (axisOccupiedProjectLinear (pairAxisImage i j v) n)
  have hs (f : P s) : axisOccupiedProject (pairAxisImage i j v) n ((pairRoot:ℂ) • f)=
      (pairRoot:ℂ) • axisOccupiedProject (pairAxisImage i j v) n f :=
    map_smul (axisOccupiedProjectLinear (pairAxisImage i j v) n) _ _
  rw [all_jet_row_apply,all_jet_row_apply]
  split_ifs
  · fin_cases r
    · change axisOccupiedProject (pairAxisImage i j v) n (pairCenterRead i j (allCenterGround i j a F b))=_
      rw [occupied_internal_center_read hne hu hv,hg]
      rfl
    · change axisOccupiedProject (pairAxisImage i j v) n ((pairRoot:ℂ) • pairCenterRead i j (allCenterPlus i j a F b))=_
      rw [hs,occupied_internal_center_read hne hu hv,hp]
      rfl
    · change axisOccupiedProject (pairAxisImage i j v) n ((pairRoot:ℂ) • pairCenterRead i j (allCenterDouble i j a F b))=_
      rw [hs,occupied_internal_center_read hne hu hv,hd]
      rfl
  · fin_cases r
    · change axisOccupiedProject (pairAxisImage i j v) n (pairCenterRead i j (allCenterAnti i j a F b))=_
      rw [occupied_internal_center_read hne hu hv,ha]
      rfl
    · exact hz
    · exact hz
  · fin_cases r
    · change axisOccupiedProject (pairAxisImage i j v) n (pairCenterRead i j (allCenterDouble i j a F b))=_
      rw [occupied_internal_center_read hne hu hv,hd]
      rfl
    · exact hz
    · exact hz
  · exact hz

theorem occupied_all_weighted_row {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hu : dot v v=1) (hv : v i=v j) (p n : ℕ) (F : Wave s)
    (b : Pattern s × (StaticD01.Order p × Fin 3)) :
    axisOccupiedProject (pairAxisImage i j v) n (allWeightedRow p i j b F)=
      allWeightedRow p i j b (occupiedWave v n F) := by
  change axisOccupiedProjectLinear (pairAxisImage i j v) n _ = _
  unfold allWeightedRow
  split_ifs
  · simp only [LinearMap.smul_apply,map_smul]
    congr 1
    exact occupied_all_jet_row hne hu hv _ _ n F _ _
  · simp

end
end FQHEResearch.StaticD05
