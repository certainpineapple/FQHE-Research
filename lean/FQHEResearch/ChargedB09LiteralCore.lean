import FQHEResearch.ChargedB09Orbital
import FQHEResearch.ChargedB08Slater

/-! Literal physical polynomial readout before the sparse three-mask
aggregation. This is not a claim that the aggregation is correct. -/

namespace FQHEResearch.ChargedB09
open Promotion

noncomputable def literalRows (k : ℕ) (R : Fin 8 → ℕ) : Fin 8 → Operator :=
  fun i => (orbital (level k (R i)) (orbit (R i))).op

noncomputable def literalCoeff (W : Fin 8 → Operator) (e : Fin 8 → Fin 18) : ℂ :=
  ∑ π : chargedPowerCopies 2 8, chargedPowerCopySign π *
    (Promotion.matrix (p:=2) (q:=7) (m:=3) W π e).det

theorem literal_coeff (W : Fin 8 → Operator) (e : Fin 8 → Fin 18) :
    MvPolynomial.coeff (chargedExponentVector fun i => (e i).val)
      (Promotion.slater (q:=7) (m:=3) 2 W) = literalCoeff W e := by
  classical
  unfold Promotion.slater literalCoeff
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · rw [if_pos rfl]
  · intro j _ hne
    have he : chargedExponentVector (fun i => (j i).val) ≠
        chargedExponentVector (fun i => (e i).val) := by
      intro hh
      apply hne
      have hf := Finsupp.equivFunOnFinite.symm.injective hh
      funext i
      exact Fin.ext (congrFun hf i)
    simp only [he,Ne.symm he,if_false]
  · intro h
    exact (h (Finset.mem_univ e)).elim

private theorem literal_det_expansion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ):ℂ) *
      ∏ i, M (σ i) i) := by
  rw [Matrix.det_apply]
  simp only [Units.smul_def,zsmul_eq_mul]

theorem literal_expansion (W : Fin 8 → Operator) (e : Fin 8 → Fin 18) :
    literalCoeff W e = ∑ π : chargedPowerCopies 2 8,
      ∑ σ : Equiv.Perm (Fin 8), chargedPowerCopySign π *
        (((Equiv.Perm.sign σ : ℤ):ℂ) *
          ∏ i, W (σ i) (Promotion.input (p:=2) (q:=7) π i) (e i)) := by
  unfold literalCoeff
  apply Finset.sum_congr rfl
  intro π _
  rw [literal_det_expansion,Finset.mul_sum] <;> rfl

theorem orbital_entry (l i : ℕ) (t : Fin 15) (e : Fin 18) :
    (orbital l i).op t e =
      if e.val + l = t.val + i then (coeff l i t.val : ℂ) else 0 := by
  unfold orbital Diagonal.op
  have he : ((e.val:ℤ) = t.val + ((i:ℤ)-l)) ↔
      e.val+l=t.val+i := by omega
  simp only [he]

/-- Row reindexing already has the exact determinant sign; no mask
normalization or arbitrary selected coefficient is assumed. -/
theorem literal_row_swap (W : Fin 8 → Operator) (e : Fin 8 → Fin 18)
    (a b : Fin 8) (hne : a ≠ b) :
    literalCoeff (W ∘ Equiv.swap a b) e = -literalCoeff W e := by
  unfold literalCoeff
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro π _
  have hm : Promotion.matrix (p:=2) (q:=7) (m:=3) (W ∘ Equiv.swap a b) π e =
      (Promotion.matrix (p:=2) (q:=7) (m:=3) W π e).submatrix (Equiv.swap a b) id := by
    ext r i
    rfl
  rw [hm,Matrix.det_permute,Equiv.Perm.sign_swap hne]
  simp

end FQHEResearch.ChargedB09
