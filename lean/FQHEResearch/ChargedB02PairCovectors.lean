import FQHEResearch.ChargedB02QHPairChain
import FQHEResearch.ChargedB02CovectorEval

namespace FQHEResearch
open scoped BigOperators

theorem chargedB02_pair_covector_replace {a q : ℕ} (w : ℂ)
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)=
      chargedContract (chargedB02BasisB w) (chargedContract (chargedEvalCovector 0 w) T) := by
  classical
  let f := chargedEvalCovector (a:=a) 0 w
  let g := chargedEvalCovector (a:=a) 1 w
  have hz := chargedContract_repeat_zero T (chargedTensorAlt_to_head T hAlt) f
  funext u
  have h : chargedContract f (chargedContract f T) u = (0 : ℂ) := congrFun hz u
  change chargedContract g (chargedContract f T) u =
    chargedContract (chargedB02BasisB w) (chargedContract f T) u
  calc
    _ = chargedContract g (chargedContract f T) u -
        w*chargedContract f (chargedContract f T) u := by rw [h,mul_zero,sub_zero]
    _ = _ := by
      simp only [chargedContract,chargedB02BasisB_eval,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [f,g]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- Ordered covectors of all pair reductions followed by arbitrary
remaining row covectors. The second covector of each pair is B. -/
noncomputable def chargedB02Interleave {a : ℕ} (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→(Fin (n+1)→(Fin 2 × Fin a)→ℂ)→
      (Fin (chargedB02RemainingCount n h+1)→(Fin 2 × Fin a)→ℂ)
  | 0,_,F=>F
  | h+1,z,F=>Fin.cons (chargedEvalCovector 0 (z 0))
      (Fin.cons (chargedB02BasisB (z 0)) (chargedB02Interleave n h (Fin.tail z) F))

theorem chargedB02PairChain_covector_eval {a : ℕ} (n h : ℕ) (z : Fin h→ℂ)
    (F : Fin (n+1)→(Fin 2 × Fin a)→ℂ)
    (T : (Fin (chargedB02RemainingCount n h+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) :
    chargedB02CovectorEval F (chargedB02PairChain n h z T)=
      chargedB02CovectorEval (chargedB02Interleave n h z F) T := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let F' := chargedB02Interleave n h (Fin.tail z) F
    let f := chargedEvalCovector (a:=a) 0 (z 0)
    let g := chargedEvalCovector (a:=a) 1 (z 0)
    let B := chargedB02BasisB (a:=a) (z 0)
    let U := chargedContract g (chargedContract f T)
    have hU : chargedTensorAlt U := chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _
    have h1 := chargedB02CovectorEval_head (Fin.cons f (Fin.cons B F')) T
    have h2 := chargedB02CovectorEval_head (Fin.cons B F') (chargedContract f T)
    have h3 := congrArg (chargedB02CovectorEval F') (chargedB02_pair_covector_replace (z 0) T hAlt)
    exact (ih (Fin.tail z) U hU).trans (h3.trans (h2.symm.trans h1.symm))

/-- Marks all pair-B columns and the first residual B column.
There are exactly h+1 distinct marked columns. -/
def chargedB02MarkedB (n : ℕ) :
    (h : ℕ)→Fin (h+1)→Fin (chargedB02RemainingCount n h+1)
  | 0,_=>0
  | h+1,j=>Fin.cases 1 (fun k=>(chargedB02MarkedB n h k).succ.succ) j

theorem chargedB02MarkedB_injective (n h : ℕ) :
    Function.Injective (chargedB02MarkedB n h) := by
  induction h with
  | zero => intro i j h; exact (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm
  | succ h ih =>
    intro i j hEq
    revert hEq
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro; rfl
    · intro j he
      have hv := congrArg Fin.val he
      change 1=(chargedB02MarkedB n h j).val+1+1 at hv
      omega
    · intro i he
      have hv := congrArg Fin.val he
      change (chargedB02MarkedB n h i).val+1+1=1 at hv
      omega
    · intro i j he
      apply Fin.succ_inj.mpr
      apply ih
      exact Fin.succ_inj.mp (Fin.succ_inj.mp he)

theorem chargedB02MarkedB_covector {a : ℕ} (n h : ℕ) (z : Fin h→ℂ)
    (F : Fin (n+1)→(Fin 2 × Fin a)→ℂ) (w : ℂ)
    (hF : F 0=chargedB02BasisB w) (j : Fin (h+1)) :
    ∃ v : ℂ,chargedB02Interleave n h z F (chargedB02MarkedB n h j)=chargedB02BasisB v := by
  induction h with
  | zero => exact ⟨w,hF⟩
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · exact ⟨z 0,by simp [chargedB02Interleave,chargedB02MarkedB]⟩
    · intro k
      simpa only [chargedB02Interleave,chargedB02MarkedB,Fin.cases_succ,Fin.cons_succ] using
        ih (Fin.tail z) k

theorem chargedB02CovectorEval_delta {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (T : (Fin q→I)→ℂ) (u : Fin q→I) :
    chargedB02CovectorEval (fun i r=>if r=u i then 1 else 0) T=T u := by
  classical
  rw [chargedB02CovectorEval_explicit,Finset.sum_eq_single u]
  · simp
  · intro r hr hne
    have he : ∃ i,r i≠u i := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    obtain ⟨i,hi⟩ := he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero]
  · simp

end FQHEResearch
