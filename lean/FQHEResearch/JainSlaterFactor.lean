import FQHEResearch.JainSlaterGroups
import FQHEResearch.JainSlaterFrame
import FQHEResearch.JainPairPrefix

open Matrix Equiv Equiv.Perm
open scoped BigOperators

namespace FQHEResearch.JainSlaterFactor

open FQHEResearch.JainSlaterGroups
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainPairPrefix

/-- Scaled projected Slater row weights, exactly Paper I Eq. (9).
The factor common to every row has been removed. The argument a
gives the actual input Vandermonde exponent on each particle. -/
noncomputable def physicalWeight {n : ℕ} (M : ℝ)
    (a : Fin n × Bool → ℝ) : Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  Matrix.of fun r c =>
    if r.2 then M+1-a c-(r.1.val : ℝ) else a c+(r.1.val : ℝ)

/-- For a particular allowed pair orientation only entries with the
required displacement are retained. -/
noncomputable def orientedMatrix {n : ℕ} (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  restrictedSlater (physicalWeight M a) rowLabel (columnLabel o)

noncomputable def alignedMatrix {n : ℕ} (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  (orientedMatrix M a o).submatrix id (alignment o)

theorem fiber_entry {n : ℕ} (M : ℝ) (a : Fin n × Bool → ℝ)
    (o : Fin n → Equiv.Perm Bool) (g : Fin (n+1))
    (i j : {i : Fin n × Bool // rowLabel i=g}) :
    displacementFiber (alignedMatrix M a o) rowLabel g i j =
      physicalWeight M a i.val (alignment o j.val) := by
  simp only [displacementFiber,alignedMatrix,orientedMatrix,Matrix.submatrix_apply,id_eq]
  unfold restrictedSlater
  rw [alignment_labels,i.prop,j.prop,if_pos rfl]

/-- The actual two-row interior fiber is the exact repeated-row
minor from the prior polynomial calculation. -/
theorem middleFiber_det {n : ℕ} (M : ℝ) (a : Fin n × Bool → ℝ)
    (o : Fin n → Equiv.Perm Bool) (g : Fin (n+1)) (hpos : 0<g.val)
    (hlt : g.val<n) :
    (displacementFiber (alignedMatrix M a o) rowLabel g).det =
      (M+2)*(a (alignment o (lowerRow g hlt))-
        a (alignment o (upperRow g hpos))) := by
  let e := middleFiberEquiv g hpos hlt
  have h0 : (e 0).val=upperRow g hpos := by
    simp [e,middleFiberEquiv,upperElt]
  have h1 : (e 1).val=lowerRow g hlt := by
    simp [e,middleFiberEquiv,lowerElt]
  have hsub : ((displacementFiber (alignedMatrix M a o) rowLabel g).submatrix e e) =
      repeatedRowMinor M ((g.val : ℝ)-1)
        (a (alignment o (upperRow g hpos)))
        (a (alignment o (lowerRow g hlt))) := by
    ext i j
    simp only [Matrix.submatrix_apply,fiber_entry]
    have hg : 1≤g.val := hpos
    fin_cases i <;> fin_cases j <;>
      simp [h0,h1,physicalWeight,repeatedRowMinor,upperRow,lowerRow,
        Nat.cast_sub hg,Nat.cast_one] <;> ring
  calc
    _ = ((displacementFiber (alignedMatrix M a o) rowLabel g).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = _ := by rw [hsub,repeatedRowMinor_det]

/-- Left singleton row is the shift -1 derivative with input
exponent a, exactly the endpoint weight in Paper I line133. -/
theorem leftFiber_det {n : ℕ} (hn : 0<n) (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool) :
    (displacementFiber (alignedMatrix M a o) rowLabel (0 : Fin (n+1))).det =
      a (alignment o (lowerRow 0 hn)) := by
  let e := leftFiberEquiv n hn
  calc
    _ = ((displacementFiber (alignedMatrix M a o) rowLabel (0 : Fin (n+1))).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = _ := by
      rw [Matrix.det_fin_one]
      simp [Matrix.submatrix_apply,fiber_entry,e,leftFiberEquiv,lowerElt,
        physicalWeight,lowerRow]

/-- Right singleton row is the shift n-1 derivative; with physical
M=q(2n-1)+n-2 its weight is exactly q(2n-1)-a. -/
theorem rightFiber_det {n : ℕ} (hn : 0<n) (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool) :
    (displacementFiber (alignedMatrix M a o) rowLabel
      (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))).det =
      M+2-(n : ℝ)-a (alignment o (upperRow ⟨n,Nat.lt_succ_self n⟩ hn)) := by
  let e := rightFiberEquiv n hn
  calc
    _ = ((displacementFiber (alignedMatrix M a o) rowLabel
      (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = _ := by
      rw [Matrix.det_fin_one]
      have hnn : 1≤n := hn
      simp [Matrix.submatrix_apply,fiber_entry,e,rightFiberEquiv,upperElt,
        physicalWeight,upperRow,Nat.cast_sub hnn,Nat.cast_one]
      <;> ring

/-- The explicit scalar for every displacement fiber, including
both true singleton endpoint rows. -/
noncomputable def groupFactor {n : ℕ} (hn : 0<n) (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool)
    (g : Fin (n+1)) : ℝ :=
  if h0 : g.val=0 then
    a (alignment o (lowerRow g (by omega)))
  else if hN : g.val=n then
    M+2-(n : ℝ)-a (alignment o (upperRow g (by omega)))
  else
    (M+2)*(a (alignment o (lowerRow g (by have h:=g.isLt; omega)))-
      a (alignment o (upperRow g (by omega))))

theorem groupFactor_eq_det {n : ℕ} (hn : 0<n) (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool)
    (g : Fin (n+1)) :
    (displacementFiber (alignedMatrix M a o) rowLabel g).det =
      groupFactor hn M a o g := by
  by_cases h0 : g.val=0
  · have h : g=0 := Fin.ext h0
    subst g
    simpa [groupFactor] using leftFiber_det hn M a o
  · by_cases hN : g.val=n
    · have h : g=(⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)) := Fin.ext hN
      subst g
      simpa [groupFactor,show n≠0 by omega] using rightFiber_det hn M a o
    · have hp : 0<g.val := Nat.pos_of_ne_zero h0
      have hl : g.val<n := by have h:=g.isLt; omega
      simpa [groupFactor,h0,hN] using middleFiber_det M a o g hp hl

/-- Signed full determinant factorization for *every* fixed
prefix-saturated orientation and every integer/real input exponent
configuration. Both singleton boundary weights are included, and the
permutation sign is explicit. -/
theorem orientedSlater_factor (n : ℕ) (hn : 0<n) (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool) :
    ((sign (alignment o) : ℤ) : ℝ)*(orientedMatrix M a o).det =
      ∏ g,groupFactor hn M a o g := by
  calc
    _ = ∏ g,(displacementFiber (alignedMatrix M a o) rowLabel g).det :=
      alignedSlater_product (physicalWeight M a) rowLabel (columnLabel o)
        (alignment o) (alignment_labels o)
    _ = _ := Finset.prod_congr rfl (fun g _ => groupFactor_eq_det hn M a o g)

/-- Orientations contribute their own pair signs, not an unidentified
global determinant sign. The exact sign is its own inverse. -/
theorem orientedSlater_signed_product (n : ℕ) (hn : 0<n) (M : ℝ)
    (a : Fin n × Bool → ℝ) (o : Fin n → Equiv.Perm Bool) :
    (orientedMatrix M a o).det =
      (((∏ j,sign (o j)) : ℤ) : ℝ)*∏ g,groupFactor hn M a o g := by
  have hs : sign (alignment o)*sign (alignment o)=1 := calc
    _ = sign (alignment o)*sign (alignment o)⁻¹ :=
      congrArg (sign (alignment o)*·) (sign_inv (alignment o)).symm
    _ = _ := by rw [← map_mul,mul_inv_cancel,map_one]
  have hsR : ((sign (alignment o) : ℤ) : ℝ)*
      ((sign (alignment o) : ℤ) : ℝ)=1 := by
    rw [← Int.cast_mul,← Units.val_mul,hs]
    simp
  calc
    _ = ((sign (alignment o) : ℤ) : ℝ)*
        (((sign (alignment o) : ℤ) : ℝ)*(orientedMatrix M a o).det) := by
      rw [← mul_assoc,hsR,one_mul]
    _ = _ := by rw [orientedSlater_factor n hn M a o,alignment_sign,Units.coe_prod]

end FQHEResearch.JainSlaterFactor
