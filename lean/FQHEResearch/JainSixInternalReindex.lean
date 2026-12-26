import FQHEResearch.JainSixExplicitFrames
import FQHEResearch.JainSixCoefficientFactor

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixCommonRows
open FQHEResearch.JainSlaterGroups
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

/-- Actual internal permutation data in the common six
particle coordinate frame, not a separate physical model. -/
noncomputable def insideInput {n q : ℕ} (hn : 3≤n)
    (a : Fin q→Equiv.Perm (Block n true)) (c : Fin 6) : ℕ :=
  ∑ f,((insideFrame hn).symm (a f (insideFrame hn c))).val

def insideOutput {n : ℕ} (hn : 3≤n) (m : Part n→ℕ) (c : Fin 6) : ℕ :=
  m (insideFrame hn c).val

theorem assemble_inside_apply {n q : ℕ} (hn : 3≤n)
    (a : Fin q→Equiv.Perm (Block n true)) (b : Fin q→Equiv.Perm (Block n false))
    (f : Fin q) (c : Fin 6) :
    assembleFamily a b f (insideFrame hn c).val=(a f (insideFrame hn c)).val := by
  have hc := (insideFrame hn c).prop
  simp [assembleFamily,assemble,FQHEResearch.JainSixVandermondeSplit.partition,hc]

theorem insideInput_actual {n q : ℕ} (hn : 3≤n)
    (a : Fin q→Equiv.Perm (Block n true)) (b : Fin q→Equiv.Perm (Block n false)) (c : Fin 6) :
    inputExponent (assembleFamily a b) (insideFrame hn c).val=insideInput hn a c := by
  unfold inputExponent insideInput
  apply Finset.sum_congr rfl
  intro f _
  rw [assemble_inside_apply hn a b f c]
  have h := insideFrame_label hn ((insideFrame hn).symm (a f (insideFrame hn c)))
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem explicitRow_val {n : ℕ} (hn : 4≤n) (upper : Bool) (i : Fin 6) :
    (explicitRowEquiv hn upper i).val=physicalRowFrame hn upper i := by
  rfl

theorem explicitCol_base {n : ℕ} (hn : 3≤n) (S : Finset ℕ) (hS : AlignExists n S) (j : Fin 6) :
    canonicalBase n S (explicitColEquiv hn S hS j).val=(insideFrame hn j).val := by
  change canonicalBase n S ((canonicalBase n S).symm (insideFrame hn j).val)=_
  exact (canonicalBase n S).apply_symm_apply _

/-- The actual canonical internal determinant matrix reindexed
to the literal six physical row labels and fixed particle
column order is EXACTLY physicalSix. Output restrictions and
actual row weights are both retained. -/
theorem inside_block_matrix {n q : ℕ} (hn : 4≤n) (upper : Bool)
    (hS : AlignExists n (selectedSet upper)) (M : ℝ)
    (a : Fin q→Equiv.Perm (Block n true)) (b : Fin q→Equiv.Perm (Block n false))
    (m : Part n→ℕ) :
    (displacementFiber
      ((restrictedSlater (outputRestrictedMatrix M (assembleFamily a b) m)
        (sixRows (selectedSet upper)) sixCols).submatrix id (canonicalBase n (selectedSet upper)))
      (sixRows (selectedSet upper)) true).submatrix
        (explicitRowEquiv hn upper) (explicitColEquiv (by omega) (selectedSet upper) hS) =
      physicalSix (insideInput (by omega : 3≤n) a) (insideOutput (by omega : 3≤n) m) M upper := by
  apply Matrix.ext
  intro i j
  let h3 : 3≤n := by omega
  change restrictedSlater (outputRestrictedMatrix M (assembleFamily a b) m)
    (sixRows (selectedSet upper)) sixCols (explicitRowEquiv hn upper i).val
      (canonicalBase n (selectedSet upper) (explicitColEquiv h3 (selectedSet upper) hS j).val)=_
  rw [explicitRow_val,explicitCol_base]
  have hrow := physicalRowFrame_mem hn upper i
  have hcol := (insideFrame h3 j).prop
  simp only [restrictedSlater,hrow,hcol,if_pos rfl]
  unfold outputRestrictedMatrix physicalWeight
  simp only [Matrix.of_apply,insideInput_actual h3 a b j]
  change (if insideInput h3 a j+(rowLabel (physicalRowFrame hn upper i)).val=
      insideOutput h3 m j then _ else 0)=_
  fin_cases i <;> cases upper <;>
    simp [physicalSix,physicalRowFrame,rowLabel,rowAt] <;>
    split_ifs <;> push_cast <;> ring

set_option maxRecDepth 4096 in
/-- Determinant under independent row/column finite frames has
one fixed frame permutation sign. This sign depends only on
n and selected row set, not on any electronic exponent/π data. -/
theorem determinant_frame_sign {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R R ℝ) (r c : Fin 6 ≃ R) :
    (A.submatrix r c).det=
      ((sign (c.trans r.symm):ℤ):ℝ)*A.det := by
  let τ := c.trans r.symm
  have he : (A.submatrix r r).submatrix id τ=A.submatrix r c := by
    apply Matrix.ext
    intro i j
    simp [τ,Matrix.submatrix]
  rw [← he, Matrix.det_permute', Matrix.det_submatrix_equiv_self]

set_option maxRecDepth 4096 in
/-- Actual canonical internal block, signed by a fixed frame,
has precisely the two fixed six-variable determinant directions
after the physical row rebase. No M-dependent wavefunction
shape remains; M enters only through scalar coefficients. -/
theorem internal_block_two_directions {n q : ℕ} (hn : 4≤n) (upper : Bool)
    (hS : AlignExists n (selectedSet upper)) (M : ℝ)
    (a : Fin q→Equiv.Perm (Block n true)) (b : Fin q→Equiv.Perm (Block n false))
    (m : Part n→ℕ) :
    ((sign ((explicitColEquiv (by omega : 3≤n) (selectedSet upper) hS).trans
       (explicitRowEquiv hn upper).symm):ℤ):ℝ)*
      blockDet (selectedSet upper) true M (assembleFamily a b) m =
      (M+2)^2*
        ((if upper then M-1 else 3)*
          (commonSix (insideInput (by omega : 3≤n) a) (insideOutput (by omega : 3≤n) m) 1 0).det+
         (if upper then -1 else 1)*
          (commonSix (insideInput (by omega : 3≤n) a) (insideOutput (by omega : 3≤n) m) 0 1).det) := by
  let A := displacementFiber
      ((restrictedSlater (outputRestrictedMatrix M (assembleFamily a b) m)
        (sixRows (selectedSet upper)) sixCols).submatrix id (canonicalBase n (selectedSet upper)))
      (sixRows (selectedSet upper)) true
  have h := determinant_frame_sign A (explicitRowEquiv hn upper)
    (explicitColEquiv (by omega : 3≤n) (selectedSet upper) hS)
  have he := inside_block_matrix hn upper hS M a b m
  change A.submatrix (explicitRowEquiv hn upper)
      (explicitColEquiv (by omega : 3≤n) (selectedSet upper) hS)=_ at he
  calc
    _ = (A.submatrix (explicitRowEquiv hn upper) (explicitColEquiv (by omega : 3≤n) (selectedSet upper) hS)).det := h.symm
    _ = (physicalSix (insideInput (by omega : 3≤n) a) (insideOutput (by omega : 3≤n) m) M upper).det := congrArg Matrix.det he
    _ = _ := physicalSix_two_directions _ _ _ _

end FQHEResearch.JainSixInternalReindex
