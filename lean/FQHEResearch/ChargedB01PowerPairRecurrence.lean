import FQHEResearch.ChargedB01PowerPairSum
import FQHEResearch.ChargedFullPairRecurrence

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

/-- Arbitrary-power physical two-head recurrence on all tail rows.
The pair is contracted before spectator derivatives, but their
actual order is preserved. -/
theorem chargedPowerPair_recurrence_of_list {a q : ℕ} (p : ℕ) (hp : 1≤p) (κ w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ)
    (T : (Fin (q+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) :
    chargedPowerPairReduction p (q+1) w
      (chargedQPProjectOnList (chargedPowerBasisA κ (chargedPowerC p)) chargedPowerBasisB
        (fun _=>0) T (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1])
        ((chargedDifference (0 : Fin (q+3)) 1)^p*H)) =
      C (chargedPowerPairScalar p κ)*
        chargedQPProjectOnList (chargedPowerBasisA κ (chargedPowerC p)) chargedPowerBasisB
          (fun _=>0) (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
          l (chargedPairSpecialize (q+1) w H) := by
  classical
  let A := chargedPowerBasisA (a:=a) κ (chargedPowerC p)
  let B := chargedPowerBasisB (a:=a)
  change chargedPowerPairReduction p (q+1) w
      (chargedQPProjectOnList A B (fun _=>0) T
        (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1])
        ((chargedDifference (0 : Fin (q+3)) 1)^p*H)) = _
  unfold chargedQPProjectOnList
  simp only [map_sum,chargedPowerPairReduction_Cmul,chargedQPSecondRowsApply_append,
    chargedPowerPairReduction_rows_tail,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C]
  rw [chargedPairSuffix_sum]
  have hsum :
      (∑ u : Fin (q+1)→Fin 2 × Fin a,∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
        (C (T (Fin.cons i (Fin.cons j u)))*chargedQPSecondRowsApply A B (fun _=>0) u l
          (chargedPowerPairReduction p (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j)
              ((chargedDifference 0 1)^p*H)))))) =
      ∑ u : Fin (q+1)→Fin 2 × Fin a,chargedQPSecondRowsApply A B (fun _=>0) u l
        (∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,C (T (Fin.cons i (Fin.cons j u)))*
          chargedPowerOrderedPair p κ w H i j) := by
    simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul,
      chargedPowerOrderedPair,A,B]
  have hone (i j : Fin 2 × Fin a) (u : Fin (q+1)→Fin 2 × Fin a) :
      (Fin.cons i (Fin.cons j u) : Fin (q+3)→Fin 2 × Fin a) 1 = j := by
    change (Fin.cons i (Fin.cons j u) : Fin (q+3)→Fin 2 × Fin a)
      (Fin.succ (0 : Fin (q+2))) = j
    simp only [Fin.cons_succ,Fin.cons_zero]
  simp only [Fin.cons_zero,Fin.cons_succ,hone]
  rw [hsum]
  simp_rw [chargedPowerOrderedPair_sum p hp κ w H T (chargedTensorAlt_to_head T hAlt),
    chargedQPSecondRowsApply_Cmul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [A,B,map_mul]
  ring

theorem chargedPowerPair_recurrence {a q : ℕ} (p : ℕ) (hp : 1≤p) (κ w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ)
    (T : (Fin (q+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedPowerPairReduction p (q+1) w
      (chargedPowerProjection κ (chargedPowerC p) T
        ((chargedDifference (0 : Fin (q+3)) 1)^p*H)) =
      C (chargedPowerPairScalar p κ)*
        chargedPowerProjection κ (chargedPowerC p)
          (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
          (chargedPairSpecialize (q+1) w H) := by
  have he : List.finRange (q+3)=[0,1]++(List.finRange (q+1)).map (fun i=>i.succ.succ) := by
    rw [List.finRange_succ_eq_map,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    rfl
  have hperm : (List.finRange (q+3)).Perm
      ((List.finRange (q+1)).map (fun i=>i.succ.succ)++[0,1]) := by
    rw [he]
    apply List.perm_append_comm
  unfold chargedPowerProjection
  rw [chargedQPProjectOnList_perm _ _ _ T hperm]
  exact chargedPowerPair_recurrence_of_list p hp κ w H T hAlt (List.finRange (q+1))

end FQHEResearch
