import FQHEResearch.ChargedB02QPComplementMonomialBasis

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPEq6RowSumA (m : ℕ) (P : ℂ)
    (x : (Fin (m+2)⊕Fin (m+2))→ℂ) : ℂ[X] :=
  ∑ i,C (x i)*chargedQPEq6LowA (m+1) P i

noncomputable def chargedQPEq6RowSumB (m : ℕ)
    (x : (Fin (m+2)⊕Fin (m+2))→ℂ) : ℂ[X] :=
  ∑ i,C (x i)*chargedQPEq6LowB (m+1) i

theorem chargedQPEq6RowSumA_coeffPoly (m : ℕ) (P : ℂ)
    (x : (Fin (m+2)⊕Fin (m+2))→ℂ) :
    chargedQPEq6RowSumA m P x=chargedCoefficientPolynomial
      (fun i : Fin (m+2)=>if i=Fin.last (m+1) then -P*x (Sum.inr i) else x (Sum.inr i)) := by
  classical
  unfold chargedQPEq6RowSumA
  rw [Fintype.sum_sum_type]
  simp only [chargedQPEq6LowA,mul_zero,Finset.sum_const_zero,zero_add,chargedCoefficientPolynomial]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i=Fin.last (m+1)
  · subst i
    simp only [if_true,Fin.val_last,map_mul,map_neg]
    ring
  · simp [he]

theorem chargedQPEq6RowSumB_coeffPoly (m : ℕ)
    (x : (Fin (m+2)⊕Fin (m+2))→ℂ) :
    chargedQPEq6RowSumB m x=
      chargedCoefficientPolynomial (fun i : Fin (m+2)=>x (Sum.inl i))+
      C (x (Sum.inr (Fin.last (m+1))))*X^(m+2) := by
  classical
  unfold chargedQPEq6RowSumB
  rw [Fintype.sum_sum_type]
  simp only [chargedQPEq6LowB,chargedCoefficientPolynomial]
  congr 1
  rw [Finset.sum_eq_single (Fin.last (m+1))]
  · simp
  · intro i hi hne
    simp [hne]
  · simp

/-- Actual complete lower-shell row basis map into original Eq5.
The chosen negative boundary row enforces the literal highest
coefficient -P relation. -/
noncomputable def chargedQPEq6CoordinateLinear (m : ℕ) (P : ℂ) :
    ((Fin (m+2)⊕Fin (m+2))→ℂ)→ₗ[ℂ]chargedOriginalRowSpace m P where
  toFun x := ⟨(chargedQPEq6RowSumA m P x,chargedQPEq6RowSumB m x),by
    have hA := chargedQPEq6RowSumA_coeffPoly m P x
    have hB := chargedQPEq6RowSumB_coeffPoly m x
    refine ⟨?_,?_,?_⟩
    · rw [hA]
      exact chargedCoefficientPolynomial_bound (by omega) _
    · rw [hB]
      intro i hi
      rw [coeff_add,chargedCoefficientPolynomial_bound (by omega) _ i (by omega),coeff_C_mul,coeff_X_pow]
      have hne : m+2≠i := by omega
      simp [hne,Ne.symm hne]
    · rw [hA,hB]
      have ht := chargedCoefficientPolynomial_coeff
        (fun i : Fin (m+2)=>if i=Fin.last (m+1) then -P*x (Sum.inr i) else x (Sum.inr i))
        (Fin.last (m+1))
      simp only [Fin.val_last,if_pos rfl] at ht
      rw [ht,coeff_add,chargedCoefficientPolynomial_bound (by omega) _ (m+2) (by omega),
        coeff_C_mul,coeff_X_pow,if_pos rfl,zero_add,mul_one,if_true]⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · change chargedQPEq6RowSumA m P (x+y)=chargedQPEq6RowSumA m P x+chargedQPEq6RowSumA m P y
      simp only [chargedQPEq6RowSumA,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    · change chargedQPEq6RowSumB m (x+y)=chargedQPEq6RowSumB m x+chargedQPEq6RowSumB m y
      simp only [chargedQPEq6RowSumB,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    apply Prod.ext
    · change chargedQPEq6RowSumA m P (c • x)=c • chargedQPEq6RowSumA m P x
      rw [Algebra.smul_def c (chargedQPEq6RowSumA m P x),Polynomial.algebraMap_eq]
      simp only [chargedQPEq6RowSumA,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]
    · change chargedQPEq6RowSumB m (c • x)=c • chargedQPEq6RowSumB m x
      rw [Algebra.smul_def c (chargedQPEq6RowSumB m x),Polynomial.algebraMap_eq]
      simp only [chargedQPEq6RowSumB,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

noncomputable def chargedQPEq6CoordinateInverse (m : ℕ) (P : ℂ)
    (R : chargedOriginalRowSpace m P) : (Fin (m+2)⊕Fin (m+2))→ℂ
  | Sum.inl i=>R.val.2.coeff i.val
  | Sum.inr i=>if i=Fin.last (m+1) then R.val.2.coeff (m+2) else R.val.1.coeff i.val

/-- The Eq6 lower rows are a basis of the genuine full lower row
space, not just 2c selected rows with a favorable determinant. -/
theorem chargedQPEq6Coordinate_bijective (m : ℕ) (P : ℂ) :
    Function.Bijective (chargedQPEq6CoordinateLinear m P) := by
  classical
  let f := chargedQPEq6CoordinateLinear m P
  let g := chargedQPEq6CoordinateInverse m P
  have hleft (x : (Fin (m+2)⊕Fin (m+2))→ℂ) : g (f x)=x := by
    funext i
    cases i with
    | inl i =>
      change (chargedQPEq6RowSumB m x).coeff i.val=x (Sum.inl i)
      rw [chargedQPEq6RowSumB_coeffPoly,coeff_add,chargedCoefficientPolynomial_coeff,coeff_C_mul,coeff_X_pow]
      have hn : m+2≠i.val := by omega
      simp [hn,Ne.symm hn]
    | inr i =>
      change (if i=Fin.last (m+1) then (chargedQPEq6RowSumB m x).coeff (m+2)
        else (chargedQPEq6RowSumA m P x).coeff i.val)=x (Sum.inr i)
      by_cases hi : i=Fin.last (m+1)
      · subst i
        rw [if_pos rfl,chargedQPEq6RowSumB_coeffPoly,coeff_add,
          chargedCoefficientPolynomial_bound (by omega) _ (m+2) (by omega),
          coeff_C_mul,coeff_X_pow,if_pos rfl,zero_add,mul_one]
      · rw [if_neg hi,chargedQPEq6RowSumA_coeffPoly,chargedCoefficientPolynomial_coeff,if_neg hi]
  constructor
  · exact Function.LeftInverse.injective hleft
  · intro R
    refine ⟨g R,Subtype.ext ?_⟩
    apply Prod.ext
    · change chargedQPEq6RowSumA m P (g R)=R.val.1
      rw [chargedQPEq6RowSumA_coeffPoly]
      have he : (fun i : Fin (m+2)=>if i=Fin.last (m+1) then -P*g R (Sum.inr i) else g R (Sum.inr i))=
          fun i=>R.val.1.coeff i.val := by
        funext i
        by_cases hi : i=Fin.last (m+1)
        · subst i
          simpa only [g,chargedQPEq6CoordinateInverse,if_true,Fin.val_last] using R.property.2.2.symm
        · simp [g,chargedQPEq6CoordinateInverse,hi]
      rw [he]
      exact chargedCoefficientPolynomial_reconstruct_bound (by omega) _ R.property.1
    · change chargedQPEq6RowSumB m (g R)=R.val.2
      rw [chargedQPEq6RowSumB_coeffPoly]
      ext i
      rw [coeff_add]
      by_cases hi : i<m+2
      · have h := chargedCoefficientPolynomial_coeff (fun j : Fin (m+2)=>g R (Sum.inl j)) ⟨i,hi⟩
        rw [h,coeff_C_mul,coeff_X_pow]
        have hn : m+2≠i := by omega
        simp [g,chargedQPEq6CoordinateInverse,hn,Ne.symm hn]
      · rw [chargedCoefficientPolynomial_bound (by omega) _ i (by omega),zero_add,coeff_C_mul,coeff_X_pow]
        by_cases he : i=m+2
        · subst i
          simp [g,chargedQPEq6CoordinateInverse]
        · have hn : m+2≠i := Ne.symm he
          rw [if_neg he,R.property.2.1 i (by omega),mul_zero]

end FQHEResearch
