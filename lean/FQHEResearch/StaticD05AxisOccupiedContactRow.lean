import FQHEResearch.StaticD05AxisOccupiedCenterTransport
import FQHEResearch.StaticD05ActualContactWeighted

/-! Exact commutation of every physical weighted contact row with
the occupation projection, on internal edges only. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

private theorem lower_pair_difference (i j : Fin s) (f : P s) :
    lower (pairUnit j-pairUnit i) f=pairDiff i j f := by
  simp only [lower_apply,Pi.sub_apply,Complex.ofReal_sub,map_sub,sub_mul,
    Finset.sum_sub_distrib,pair_diff_apply]
  simp [pairUnit,apply_ite,ite_mul]

theorem axisVacuum_pair_diff {i j : Fin s} {v : Axis s} (hv : v i=v j)
    (f : P s) : axisVacuum v (pairDiff i j f)=pairDiff i j (axisVacuum v f) := by
  have h : dot (pairUnit j-pairUnit i) v=0 := by
    simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    simp [pairUnit,ite_mul,hv]
  simpa only [lower_pair_difference] using (axisVacuum_lower_comm v _ h f).symm

theorem occupied_pair_diff {i j : Fin s} {v : Axis s} (hv : v i=v j)
    (n : ℕ) (f : P s) :
    axisOccupiedProject v n (pairDiff i j f)=pairDiff i j (axisOccupiedProject v n f) := by
  have hpower : pairDiff i j (linear v^n)=0 := by
    have hd (k : Fin s) : pderiv k (linear v)=C (v k:ℂ) := by
      simp [linear,pderiv_C_mul,pderiv_X,Pi.single_apply]
    simp only [pair_diff_apply,pderiv_pow,hd,hv,sub_self]
  have hfall (k : ℕ) : ∀ f : P s, fall v k (pairDiff i j f)=pairDiff i j (fall v k f) := by
    induction k with
    | zero => intro f; simp
    | succ k hk => intro f; rw [fall_succ,fall_succ,hk,lower_pair_diff_commute]
  simp only [axisOccupiedProject,axisOccupiedTail,pair_diff_factor hpower,map_smul,
    hfall,axisVacuum_pair_diff hv]

theorem occupied_pair_derive {i j : Fin s} {v : Axis s} (hv : v i=v j)
    (p n : ℕ) (f : P s) :
    axisOccupiedProject v n (pairJetDerive p i j f)=
      pairJetDerive p i j (axisOccupiedProject v n f) := by
  unfold pairJetDerive
  split_ifs
  · rfl
  · exact occupied_pair_diff hv n f

def occupiedWave (v : Axis s) (n : ℕ) (F : Wave s) : Wave s :=
  fun b => axisOccupiedProject v n (F b)

theorem occupied_actual_pair_row {i j : Fin s} (hne : i ≠ j)
    {v : Axis s} (hu : dot v v=1) (hv : v i=v j)
    (p n : ℕ) (F : Wave s) (b : Pattern s) (r : Fin 4) :
    axisOccupiedProject (pairAxisImage i j v) n (actualPairRow p i j F b r)=
      actualPairRow p i j (occupiedWave v n F) b r := by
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
  fin_cases r <;> simp [actualPairRow,occupied_internal_center_read hne hu hv,
    occupied_pair_derive hv,hg,hp,hd,ha]

theorem occupied_weighted_pair_row {i j : Fin s} (hne : i ≠ j)
    {v : Axis s} (hu : dot v v=1) (hv : v i=v j)
    (p n : ℕ) (F : Wave s) (a : Pattern s × Fin 4) :
    axisOccupiedProject (pairAxisImage i j v) n (weightedPairRow p i j F a)=
      weightedPairRow p i j (occupiedWave v n F) a := by
  change axisOccupiedProjectLinear (pairAxisImage i j v) n _ = _
  unfold weightedPairRow
  split_ifs
  · rw [C_mul',map_smul,← C_mul']
    change C _ * axisOccupiedProject (pairAxisImage i j v) n _ = _
    rw [occupied_actual_pair_row hne hu hv]
  · simp

end
end FQHEResearch.StaticD05
