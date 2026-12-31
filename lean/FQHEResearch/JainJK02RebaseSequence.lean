import FQHEResearch.JainJK02OperatorRebase

namespace FQHEResearch.JainJK02RebaseSequence
open JainA02OperatorDeterminant JainJK02OperatorRebase

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

/-- One genuine elementary row operation, with the nonzero
scale and shear coefficient kept distinct. -/
structure Step (I : Type*) where
  dst : I
  src : I
  distinct : dst≠src
  scale : ℂ
  shear : ℂ

noncomputable def stepApply (s : Step I) (F : I→I→Op V) : I→I→Op V :=
  Function.update F s.dst (fun i=>s.scale•F s.dst i+s.shear•F s.src i)

noncomputable def rebase (L : List (Step I)) (F : I→I→Op V) : I→I→Op V :=
  match L with
  | []=>F
  | s::tl=>rebase tl (stepApply s F)

noncomputable def scaleProduct (L : List (Step I)) : ℂ :=
  (L.map Step.scale).prod

theorem rebase_det (L : List (Step I)) (F : I→I→Op V) (l : List I)
    (hl : l.Nodup) (hfull : ∀ i:I,i∈l) (v : V) :
    operatorDet (rebase L F) l v=scaleProduct L•operatorDet F l v := by
  induction L generalizing F with
  | nil=>simp [rebase,scaleProduct]
  | cons s L ih=>
    rw [rebase,ih,stepApply,operatorDet_add_row F l hl hfull s.dst s.src s.distinct,
      smul_smul]
    simp [scaleProduct,mul_comm]

theorem stepApply_other (s : Step I) (F : I→I→Op V) (r : I) (hr : r≠s.dst) :
    stepApply s F r=F r := by
  simp [stepApply,Function.update_noteq hr]

theorem rebase_other (L : List (Step I)) (F : I→I→Op V) (r : I)
    (hr : ∀ s∈L,r≠s.dst) :
    rebase L F r=F r := by
  induction L generalizing F with
  | nil=>rfl
  | cons s L ih=>
    rw [rebase,ih _ (fun t ht=>hr t (by simp [ht])),stepApply_other _ _ _ (hr s (by simp))]

end FQHEResearch.JainJK02RebaseSequence
