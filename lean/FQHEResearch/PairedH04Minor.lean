import FQHEResearch.PairedH04Boundary

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainSlaterGroups

variable {n q : ℕ} (hn : 4 ≤ n)

/-- Complete the outside block by a unit matrix in the actual ordered
six-particle frame. This keeps the sign of the complementary minor. -/
noncomputable def fill (u : Bool) (A : Matrix (Part n) (Part n) ℝ) :
    Matrix (Part n) (Part n) ℝ :=
  fun r c => if sixCols c then
    if ∃ i, physicalRowFrame hn u i = r ∧ (insideFrame (by omega : 3 ≤ n) i).val = c
      then 1 else 0
    else A r c

noncomputable def minor (u : Bool) (A : Matrix (Part n) (Part n) ℝ) :=
  restrictedSlater (fill hn u A) (sixRows (selectedSet u)) sixCols

theorem fill_identity (u : Bool) (A : Matrix (Part n) (Part n) ℝ) :
    ((displacementFiber ((minor hn u A).submatrix id (canonicalBase n (selectedSet u)))
        (sixRows (selectedSet u)) true).submatrix (explicitRowEquiv hn u)
          (explicitColEquiv (by omega) (selectedSet u) (aligned hn u))) = 1 := by
  apply Matrix.ext
  intro i j
  let hs := (show 3 ≤ n by omega)
  change minor hn u A (explicitRowEquiv hn u i).val (canonicalBase n (selectedSet u)
    (explicitColEquiv hs (selectedSet u) (aligned hn u) j).val) = _
  rw [explicitRow_val, explicitCol_base]
  have hrow : Function.Injective (physicalRowFrame hn u) := fun _ _ h =>
    (explicitRowEquiv hn u).injective (Subtype.ext h)
  have hcol : Function.Injective (fun i => (insideFrame hs i).val) := fun _ _ h =>
    (insideFrame hs).injective (Subtype.ext h)
  simp only [minor, restrictedSlater, physicalRowFrame_mem, (insideFrame hs j).prop,
    if_true, fill, hrow.eq_iff, exists_eq_left, Matrix.one_apply]
  simp only [show ((insideFrame hs i).val = (insideFrame hs j).val) = (i = j)
    from propext hcol.eq_iff]

noncomputable def frameSign (u : Bool) : ℝ :=
  ((sign (canonicalBase n (selectedSet u)) : ℤ) : ℝ) *
    ((sign ((explicitColEquiv (by omega : 3 ≤ n) (selectedSet u) (aligned hn u)).trans
      (explicitRowEquiv hn u).symm) : ℤ) : ℝ)

private theorem det_unit_frame {J : Type*} [Fintype J] [DecidableEq J] {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R R ℝ) (r c : J ≃ R) (h : A.submatrix r c = 1) :
    A.det = ((sign (c.trans r.symm) : ℤ) : ℝ) := by
  have hh : (A.submatrix r r).submatrix id (c.trans r.symm) = A.submatrix r c := by
    apply Matrix.ext
    intro i j
    simp [Matrix.submatrix]
  rw [h] at hh
  have he := congrArg Matrix.det hh
  rw [Matrix.det_permute', Matrix.det_submatrix_equiv_self, Matrix.det_one] at he
  symm at he
  let z := ((sign (c.trans r.symm) : ℤ) : ℝ)
  have h₂ : z*z = 1 := by
    let σ := c.trans r.symm
    have hσ : sign σ * sign σ = 1 := by
      simp
    unfold z
    rw [← Int.cast_mul, ← Units.val_mul, hσ]
    simp
  change 1 = z * A.det at he
  calc
    _ = (z*z)*A.det := by rw [h₂,one_mul]
    _ = _ := by rw [mul_assoc, ← he, mul_one]

set_option maxRecDepth 4096 in
theorem minor_det (u : Bool) (M : ℝ) (π : Fin q → Equiv.Perm (Part n)) (m : Part n → ℕ) :
    (minor hn u (outputRestrictedMatrix M π m)).det =
      frameSign hn u * blockDet (selectedSet u) false M π m := by
  let S := selectedSet u
  let A := outputRestrictedMatrix M π m
  let T := (minor hn u A).submatrix id (canonicalBase n S)
  let I := displacementFiber T (sixRows S) true
  let l := ((sign (canonicalBase n S) : ℤ) : ℝ)
  let r := ((sign ((explicitColEquiv (by omega : 3 ≤ n) S (aligned hn u)).trans
      (explicitRowEquiv hn u).symm) : ℤ) : ℝ)
  have h₁ : l*l = 1 := six_sign_square _
  have hi : I.det = r := det_unit_frame I (explicitRowEquiv hn u)
    (explicitColEquiv (by omega) S (aligned hn u)) (fill_identity hn u A)
  have ho : (displacementFiber T (sixRows S) false).det = blockDet S false M π m := by
    unfold blockDet
    congr 1
    apply Matrix.ext
    intro i j
    have hc := (canonicalBase_align S (aligned hn u) j.val).trans j.prop
    simp [T, minor, S, displacementFiber, restrictedSlater, fill, hc, A]
  have h := canonical_six_block_factor S (aligned hn u) (fill hn u A)
  change l * (minor hn u A).det = (displacementFiber T (sixRows S) false).det * I.det at h
  rw [ho,hi] at h
  change (minor hn u A).det = l*r*blockDet S false M π m
  calc
    _ = (l*l)*(minor hn u A).det := by rw [h₁,one_mul]
    _ = _ := by rw [mul_assoc,h]; ring

end FQHEResearch.PairedH04
