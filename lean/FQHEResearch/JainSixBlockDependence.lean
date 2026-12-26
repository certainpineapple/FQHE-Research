import FQHEResearch.JainSixVandermondeFamily

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSlaterGroups
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFactor

/-- Actual block of the physical coefficient matrix after the
fixed row alignment that depends only on the selected S. -/
noncomputable def blockDet {n q : ℕ} (S : Finset ℕ) (b : Bool)
    (M : ℝ) (π : Fin q→Equiv.Perm (Part n)) (m : Part n→ℕ) : ℝ :=
  (displacementFiber
    ((restrictedSlater (outputRestrictedMatrix M π m) (sixRows S) sixCols).submatrix id (canonicalBase n S))
    (sixRows S) b).det

/-- Exact actual determinant block locality: only the π labels
and output exponents of its OWN columns enter. No dependence
on another block's permutations or exponents is left. -/
theorem blockDet_local {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (b : Bool) (M : ℝ) (π π' : Fin q→Equiv.Perm (Part n)) (m m' : Part n→ℕ)
    (hπ : ∀ c,sixCols c=b→∀ f,π f c=π' f c)
    (hm : ∀ c,sixCols c=b→m c=m' c) :
    blockDet S b M π m=blockDet S b M π' m' := by
  unfold blockDet
  congr 1
  apply Matrix.ext
  intro i j
  have hc : sixCols (canonicalBase n S j.val)=b := (canonicalBase_align S hS j.val).trans j.prop
  have hinput : inputExponent π (canonicalBase n S j.val)=
      inputExponent π' (canonicalBase n S j.val) := by
    unfold inputExponent
    apply Finset.sum_congr rfl
    intro f _
    rw [hπ _ hc f]
  simp [displacementFiber,restrictedSlater,outputRestrictedMatrix,physicalWeight,
    Matrix.of_apply,hinput,hm _ hc]

theorem assemble_agrees_inside {n : ℕ} (a : Equiv.Perm (Block n true))
    (b b' : Equiv.Perm (Block n false)) (i : Part n) (hi : sixCols i=true) :
    assemble a b i=assemble a b' i := by
  simp [assemble,FQHEResearch.JainSixVandermondeSplit.partition,hi]

theorem assemble_agrees_outside {n : ℕ} (a a' : Equiv.Perm (Block n true))
    (b : Equiv.Perm (Block n false)) (i : Part n) (hi : sixCols i=false) :
    assemble a b i=assemble a' b i := by
  simp [assemble,FQHEResearch.JainSixVandermondeSplit.partition,hi]

def assembleFamily {n q : ℕ} (a : Fin q→Equiv.Perm (Block n true))
    (b : Fin q→Equiv.Perm (Block n false)) : Fin q→Equiv.Perm (Part n) :=
  fun f=>assemble (a f) (b f)

/-- Actual internal determinant does not see any external π.
The spectator output exponents also do not enter by blockDet_local. -/
theorem inside_block_independent {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (M : ℝ) (a : Fin q→Equiv.Perm (Block n true))
    (b b' : Fin q→Equiv.Perm (Block n false)) (m : Part n→ℕ) :
    blockDet S true M (assembleFamily a b) m=
      blockDet S true M (assembleFamily a b') m := by
  apply blockDet_local S hS
  · intro c hc f
    exact assemble_agrees_inside (a f) (b f) (b' f) c hc
  · intro c _
    rfl

theorem outside_block_independent {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (M : ℝ) (a a' : Fin q→Equiv.Perm (Block n true))
    (b : Fin q→Equiv.Perm (Block n false)) (m : Part n→ℕ) :
    blockDet S false M (assembleFamily a b) m=
      blockDet S false M (assembleFamily a' b) m := by
  apply blockDet_local S hS
  · intro c hc f
    exact assemble_agrees_outside (a f) (a' f) (b f) c hc
  · intro c _
    rfl

/-- Each actual restricted Slater determinant now factors into
two independently dependent functions: one uses only internal
Vandermonde permutations, the other only external. Frame sign
is the fixed S-dependent sign. This equality is literal, not an
assumption about physical rank. -/
theorem assembled_restricted_split {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (M : ℝ) (a : Fin q→Equiv.Perm (Block n true))
    (b : Fin q→Equiv.Perm (Block n false)) (m : Part n→ℕ) :
    ((sign (canonicalBase n S):ℤ):ℝ)*
      (restrictedSlater (outputRestrictedMatrix M (assembleFamily a b) m)
          (sixRows S) sixCols).det =
      blockDet S false M (assembleFamily (fun _=>Equiv.refl _) b) m*
      blockDet S true M (assembleFamily a (fun _=>Equiv.refl _)) m := by
  rw [canonical_six_block_factor S hS]
  change blockDet S false M (assembleFamily a b) m*
    blockDet S true M (assembleFamily a b) m=_
  rw [outside_block_independent S hS M a (fun _=>Equiv.refl _) b m,
    inside_block_independent S hS M a b (fun _=>Equiv.refl _) m]

end FQHEResearch.JainSixBlockDependence
