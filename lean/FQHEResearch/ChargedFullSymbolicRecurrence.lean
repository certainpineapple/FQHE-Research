import FQHEResearch.ChargedPairSymbolicRecurrence
import FQHEResearch.ChargedFullPairRecurrence

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

theorem chargedProjection_pair_symbolic_recurrence_of_list {a q : ℕ} (κ w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ)
    (T : (Fin (q+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (hn : l.Nodup) (hall : ∀ i,i∈l)
    (hnFull : (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1]).Nodup)
    (hallFull : ∀ i : Fin (q+3), i∈l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1]) :
    chargedPairReduction (q+1) w
      (chargedProjectionLinear κ T ((chargedDifference (0 : Fin (q+3)) 1)^2*H)) =
    C (4*κ)*chargedProjectionLinear κ
      (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
      (chargedPairSpecialize (q+1) w H) := by
  classical
  rw [chargedProjectionLinear_eq_ordered_rows κ T _ hnFull hallFull]
  simp only [map_sum,chargedPairReduction_C_mul,chargedPairReduction_rows]
  rw [chargedPairSuffix_sum]
  have he : (fun r : Fin (q+1)→Fin 2 × Fin a =>
       ∑ j : Fin 2 × Fin a, ∑ i : Fin 2 × Fin a,
         (C (T (Fin.cons i (Fin.cons j r)))*
          chargedRowsApply κ r l
            (chargedPairReduction (q+1) w
              (chargedBasisRowAt κ 0 i
                (chargedBasisRowAt κ 1 j
                  ((chargedDifference (0 : Fin (q+3)) 1)^2*H)))))) =
       fun r=> chargedRowsApply κ r l
          (∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
            (C (T (Fin.cons i (Fin.cons j r)))*chargedOrderedPairSymbolic κ w H i j)) := by
    funext r
    simp only [Fin.cons_succ,Fin.cons_zero,chargedOrderedPairSymbolic,
      chargedRowsApply_finset_sum,chargedRowsApply_C_mul]
  calc
    _ = ∑ r : Fin (q+1)→Fin 2 × Fin a, chargedRowsApply κ r l
        (∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
          (C (T (Fin.cons i (Fin.cons j r)))*chargedOrderedPairSymbolic κ w H i j)) := by
      exact congrArg (fun f : (Fin (q+1)→Fin 2 × Fin a)→MvPolynomial (Fin (q+1)) ℂ =>
        ∑ r,f r) he
    _ = _ := by
      simp_rw [chargedOrderedPairSymbolic_sum_reduction κ w H T (chargedTensorAlt_to_head T hAlt),
        chargedRowsApply_C_mul]
      rw [chargedProjectionLinear_eq_ordered_rows κ _ l hn hall,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      simp [map_mul]
      <;> ring


theorem chargedPairTailList_nodup (q : ℕ) :
    (((List.finRange q).map (fun i=>i.succ.succ))++[0,1] : List (Fin (q+2))).Nodup := by
  classical
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange _).map (fun i j h=>Fin.succ_inj.mp (Fin.succ_inj.mp h)),?_,?_⟩
  · simp
  · intro i hi hj
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h|h
    · exact Fin.succ_ne_zero _ h
    · have hv := congrArg Fin.val h
      change j.val+1+1=1 at hv
      omega

theorem chargedPairTailList_mem (q : ℕ) (i : Fin (q+2)) :
    i∈((List.finRange q).map (fun i=>i.succ.succ))++[0,1] := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨k,by simp,rfl⟩

theorem chargedProjection_pair_symbolic_recurrence {a q : ℕ} (κ w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ)
    (T : (Fin (q+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedPairReduction (q+1) w
      (chargedProjectionLinear κ T ((chargedDifference (0 : Fin (q+3)) 1)^2*H)) =
    C (4*κ)*chargedProjectionLinear κ
      (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
      (chargedPairSpecialize (q+1) w H) := by
  exact chargedProjection_pair_symbolic_recurrence_of_list κ w H T hAlt
    (List.finRange (q+1)) (List.nodup_finRange _) (by intro i; simp)
    (chargedPairTailList_nodup (q+1)) (chargedPairTailList_mem (q+1))

end FQHEResearch
