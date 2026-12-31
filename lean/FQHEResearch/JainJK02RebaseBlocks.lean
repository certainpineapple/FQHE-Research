import FQHEResearch.JainJK02RebaseSequence

namespace FQHEResearch.JainJK02RebaseBlocks
open JainA02OperatorDeterminant JainJK02RebaseSequence

variable {I V E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

theorem rebase_append (L K : List (Step I)) (F : I→I→Op V) :
    rebase (L++K) F=rebase K (rebase L F) := by
  induction L generalizing F with
  | nil=>rfl
  | cons s L ih=>exact ih (stepApply s F)

theorem scaleProduct_append (L K : List (Step I)) :
    scaleProduct (L++K)=scaleProduct L*scaleProduct K := by
  simp [scaleProduct]

/-- Ordered two-row block, using only these two rows and
changing their destination exactly once each. -/
structure Block (I : Type*) where
  r : I
  s : I
  distinct : r≠s
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

noncomputable def blockSteps (B : Block I) : List (Step I) :=
  [⟨B.r,B.s,B.distinct,B.a,B.b⟩,⟨B.s,B.r,B.distinct.symm,B.c,B.d⟩]

noncomputable def blockApply (B : Block I) (F : I→I→Op V) : I→I→Op V :=
  rebase (blockSteps B) F

theorem blockApply_r (B : Block I) (F : I→I→Op V) :
    blockApply B F B.r=fun i=>B.a•F B.r i+B.b•F B.s i := by
  simp [blockApply,blockSteps,rebase,stepApply,Function.update_of_ne B.distinct]

theorem blockApply_s (B : Block I) (F : I→I→Op V) :
    blockApply B F B.s=fun i=>B.c•F B.s i+B.d•(B.a•F B.r i+B.b•F B.s i) := by
  simp [blockApply,blockSteps,rebase,stepApply,Function.update_of_ne B.distinct.symm]

theorem blockApply_other (B : Block I) (F : I→I→Op V) (r : I)
    (hr : r≠B.r) (hs : r≠B.s) : blockApply B F r=F r := by
  simp [blockApply,blockSteps,rebase,stepApply,Function.update_of_ne hr,Function.update_of_ne hs]

noncomputable def blocks (L : List (Block I)) : List (Step I) :=
  L.flatMap blockSteps

theorem blocks_cons (B : Block I) (L : List (Block I)) :
    blocks (B::L)=blockSteps B++blocks L := rfl

theorem blocks_other (L : List (Block I)) (F : I→I→Op V) (r : I)
    (h : ∀ B∈L,r≠B.r ∧ r≠B.s) : rebase (blocks L) F r=F r := by
  induction L generalizing F with
  | nil=>rfl
  | cons B L ih=>
    rw [blocks_cons,rebase_append]
    change rebase (blocks L) (blockApply B F) r=_
    rw [ih _ (fun C hC=>h C (by simp [hC]))]
    exact blockApply_other B F r (h B (by simp)).1 (h B (by simp)).2

theorem blocks_scale (L : List (Block I)) :
    scaleProduct (blocks L)=(L.map (fun B=>B.a*B.c)).prod := by
  induction L with
  | nil=>rfl
  | cons B L ih=>
    rw [blocks_cons,scaleProduct_append,ih]
    simp [scaleProduct,blockSteps]

/-- For a target block, other blocks on either side leave both
its input rows and its output rows unchanged. -/
theorem block_in_context (L K : List (Block I)) (B : Block I) (F : I→I→Op V)
    (hLr : ∀ C∈L,B.r≠C.r ∧ B.r≠C.s)
    (hLs : ∀ C∈L,B.s≠C.r ∧ B.s≠C.s)
    (hKr : ∀ C∈K,B.r≠C.r ∧ B.r≠C.s)
    (hKs : ∀ C∈K,B.s≠C.r ∧ B.s≠C.s) :
    rebase (blocks (L++B::K)) F B.r=blockApply B F B.r ∧
    rebase (blocks (L++B::K)) F B.s=blockApply B F B.s := by
  have he : blocks (L++B::K)=blocks L++blockSteps B++blocks K := by
    simp [blocks,List.append_assoc]
  rw [he,rebase_append,rebase_append]
  change rebase (blocks K) (blockApply B (rebase (blocks L) F)) B.r=blockApply B F B.r ∧
    rebase (blocks K) (blockApply B (rebase (blocks L) F)) B.s=blockApply B F B.s
  rw [blocks_other K _ _ hKr,blocks_other K _ _ hKs,
    blockApply_r,blockApply_r,blockApply_s,blockApply_s,
    blocks_other L F B.r hLr,blocks_other L F B.s hLs]
  exact ⟨rfl,rfl⟩

end FQHEResearch.JainJK02RebaseBlocks
