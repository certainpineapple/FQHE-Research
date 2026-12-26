import FQHEResearch.JainSixBlockDependence
import FQHEResearch.JainSixCommonRows
import Mathlib.Tactic.FinCases

open Matrix Equiv
namespace FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient

/-- Actual first six electronic columns as a fixed Fin6 space,
independently of how many spectators are present. -/
def prefixBlockEquiv {n : ℕ} (hn : 3≤n) : (Fin 3×Bool) ≃ Block n true where
  toFun c := ⟨prefixEmbed hn c,by
    have hi : (prefixEmbed hn c).1.val<3 := c.1.isLt
    simp [sixCols,hi]⟩
  invFun i := (⟨i.val.1.val,by simpa [sixCols] using i.prop⟩,i.val.2)
  left_inv c := by apply Prod.ext; apply Fin.ext; rfl; rfl
  right_inv i := by apply Subtype.ext; apply Prod.ext; apply Fin.ext; rfl; rfl

def insideFrame {n : ℕ} (hn : 3≤n) : Fin 6 ≃ Block n true :=
  (particleEquiv 3).symm.trans (prefixBlockEquiv hn)

theorem insideFrame_label {n : ℕ} (hn : 3≤n) (i : Fin 6) :
    exponentLabel (insideFrame hn i).val=i.val := by
  have h := congrArg Fin.val (particleIndex_at (n:=3) i)
  change exponentLabel (particleAt (n:=3) i)=i.val at h
  exact h

def selectedSet (upper : Bool) : Finset ℕ := if upper then S1 else S0

/-- Fixed explicit six physical row labels when n≥4. At n=3
only upper last row is available (separate N=6 endpoint case). -/
def physicalRowFrame {n : ℕ} (hn : 4≤n) (upper : Bool) (i : Fin 6) : Part n :=
  ![(⟨0,by omega⟩,false),(⟨1,by omega⟩,false),
    (⟨0,by omega⟩,true),(⟨2,by omega⟩,false),(⟨1,by omega⟩,true),
    if upper then (⟨2,by omega⟩,true) else (⟨3,by omega⟩,false)] i

theorem physicalRowFrame_index {n : ℕ} (hn : 4≤n) (upper : Bool) (i : Fin 6) :
    sortedRowIndex (physicalRowFrame hn upper i)=
      if upper ∧ i.val=5 then 6 else i.val := by
  cases upper <;> fin_cases i <;>
    simp [physicalRowFrame,sortedRowIndex,
      show 1≠n by omega,show 2≠n by omega,show 3≠n by omega]

theorem physicalRowFrame_mem {n : ℕ} (hn : 4≤n) (upper : Bool) (i : Fin 6) :
    sixRows (selectedSet upper) (physicalRowFrame hn upper i)=true := by
  have hi := i.isLt
  unfold sixRows
  rw [physicalRowFrame_index]
  cases upper <;> simp [selectedSet,S0,S1] <;> split_ifs <;> omega

abbrev RowBlock (n : ℕ) (S : Finset ℕ) := {r : Part n // sixRows S r=true}

/-- Bijection from fixed six row coordinates to the genuine
selected row subtype, preserving their stated order. -/
noncomputable def explicitRowEquiv {n : ℕ} (hn : 4≤n) (upper : Bool) :
    Fin 6 ≃ RowBlock n (selectedSet upper) := by
  let F : Fin 6→RowBlock n (selectedSet upper) :=
    fun i=>⟨physicalRowFrame hn upper i,physicalRowFrame_mem hn upper i⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j h
    have he := congrArg (fun r : RowBlock n (selectedSet upper)=>sortedRowIndex r.val) h
    change sortedRowIndex (physicalRowFrame hn upper i)=sortedRowIndex (physicalRowFrame hn upper j) at he
    rw [physicalRowFrame_index,physicalRowFrame_index] at he
    apply Fin.ext
    have hi:=i.isLt
    have hj:=j.isLt
    cases upper
    · simpa using he
    · simp at he
      split_ifs at he <;> omega
  · intro r
    have hr : sortedRowIndex r.val∈selectedSet upper := by simpa [sixRows] using r.prop
    cases upper
    · have hlt : sortedRowIndex r.val<6 := by simpa [selectedSet,S0] using hr
      let i : Fin 6 := ⟨sortedRowIndex r.val,hlt⟩
      refine ⟨i,?_⟩
      apply Subtype.ext
      apply sortedRowIndex_injective n
      rw [physicalRowFrame_index]
      simp [i]
    · have hmem : sortedRowIndex r.val=6∨sortedRowIndex r.val<5 := by
        simpa [selectedSet,S1] using hr
      rcases hmem with he|hlt
      · refine ⟨5,?_⟩
        apply Subtype.ext
        apply sortedRowIndex_injective n
        rw [physicalRowFrame_index]
        have h5 : (5 : Fin 6).val=5 := rfl
        rw [h5]
        simp [he]
      · let i : Fin 6 := ⟨sortedRowIndex r.val,by omega⟩
        refine ⟨i,?_⟩
        apply Subtype.ext
        apply sortedRowIndex_injective n
        rw [physicalRowFrame_index]
        simp [i,show sortedRowIndex r.val≠5 by omega]

/-- Column frame in the aligned internal matrix: inverse fixed
canonical alignment of the literal first-six particle order. -/
noncomputable def explicitColEquiv {n : ℕ} (hn : 3≤n) (S : Finset ℕ) (hS : AlignExists n S) :
    Fin 6 ≃ RowBlock n S :=
  (insideFrame hn).trans
    ⟨fun i=>⟨(canonicalBase n S).symm i.val,by
       have h := canonicalBase_align S hS ((canonicalBase n S).symm i.val)
       rw [Equiv.apply_symm_apply] at h
       exact h.symm.trans i.prop⟩,
     fun r=>⟨canonicalBase n S r.val,(canonicalBase_align S hS r.val).trans r.prop⟩,
     by intro i; apply Subtype.ext; exact (canonicalBase n S).apply_symm_apply i.val,
     by intro i; apply Subtype.ext; exact (canonicalBase n S).symm_apply_apply i.val⟩

end FQHEResearch.JainSixExplicitFrames
