import FQHEResearch.ChargedB02QPLowNumericDet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FQHEResearch
open Polynomial Matrix Equiv Equiv.Perm
open scoped BigOperators

/-- Identity matrix with only its last row replaced by coefficients. -/
noncomputable def chargedQPLastCoeffMatrix (n : ℕ) (R : ℂ[X]) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j=>if i=Fin.last n then R.coeff j.val else if i=j then 1 else 0

/-- Its determinant is precisely the highest coefficient. Direct
Leibniz proof: any nonidentity permutation moves a nonlast row,
so the corresponding identity-row entry is zero. -/
theorem chargedQPLastCoeffMatrix_det (n : ℕ) (R : ℂ[X]) :
    (chargedQPLastCoeffMatrix n R).det=R.coeff n := by
  classical
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n+1)))]
  · have he : (∏ i : Fin (n+1),
        chargedQPLastCoeffMatrix n R ((1 : Equiv.Perm (Fin (n+1))) i) i) = R.coeff n := by
      rw [Finset.prod_eq_single (Fin.last n)]
      · simp [chargedQPLastCoeffMatrix]
      · intro i hi hne
        simp [chargedQPLastCoeffMatrix,hne]
      · simp
    rw [he]
    simp
  · intro σ hσ hne
    have hex : ∃ i : Fin (n+1),i≠Fin.last n ∧ σ i≠i := by
      by_contra H
      have hf (i : Fin (n+1)) (hi : i≠Fin.last n) : σ i=i := by
        by_contra hh
        exact H ⟨i,hi,hh⟩
      apply hne
      apply Equiv.ext
      intro i
      change σ i=i
      by_cases hi : i=Fin.last n
      · subst i
        by_contra hj
        have hh := hf (σ (Fin.last n)) hj
        exact hj (σ.injective (show σ (Fin.last n)=σ (σ (Fin.last n)) from hh.symm)).symm
      · exact hf i hi
    obtain ⟨i,hil,hi⟩ := hex
    let j := σ.symm i
    have hji : σ j=i := σ.apply_symm_apply i
    have hneji : i≠j := by
      intro h
      apply hi
      exact (congrArg σ h).trans hji
    have hz : chargedQPLastCoeffMatrix n R (σ j) j=0 := by
      simp only [hji,chargedQPLastCoeffMatrix,if_neg hil,if_neg hneji]
    have hp : (∏ j : Fin (n+1),chargedQPLastCoeffMatrix n R (σ j) j)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hp,smul_zero]
  · simp

/-- Evaluate coefficient-polynomial expansion at any center. -/
theorem chargedQPCoeffPolynomial_eval {c : ℕ} (x : Fin c→ℂ) (w : ℂ) :
    (chargedCoefficientPolynomial x).eval w=∑ i,x i*w^i.val := by
  simp only [chargedCoefficientPolynomial,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

/-- Vandermonde transpose with last evaluation row replaced by R. -/
noncomputable def chargedQPLastEvalMatrix (n : ℕ) (R : ℂ[X]) (z : Fin (n+1)→ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j=>if i=Fin.last n then R.eval (z j) else (z j)^i.val

/-- Actual interpolation determinant factor: the top coefficient
multiplies the Vandermonde. This is a literal polynomial evaluation
matrix, not a generic nonsingularity claim. -/
theorem chargedQPLastEvalMatrix_det (n : ℕ) (R : ℂ[X]) (hR : R.natDegree≤n)
    (z : Fin (n+1)→ℂ) :
    (chargedQPLastEvalMatrix n R z).det=R.coeff n*(Matrix.vandermonde z).det := by
  classical
  have he : chargedQPLastEvalMatrix n R z =
      chargedQPLastCoeffMatrix n R*(Matrix.vandermonde z).transpose := by
    ext i j
    by_cases hi : i=Fin.last n
    · simp only [chargedQPLastEvalMatrix,hi,if_true,Matrix.mul_apply,chargedQPLastCoeffMatrix,
        Matrix.transpose_apply,Matrix.vandermonde_apply]
      have hpoly := chargedCoefficientPolynomial_reconstruct (d:=n+1) R (by omega)
      have h := congrArg (fun p : ℂ[X]=>p.eval (z j)) hpoly
      change (chargedCoefficientPolynomial (fun j : Fin (n+1)=>R.coeff j.val)).eval (z j)=R.eval (z j) at h
      rw [chargedQPCoeffPolynomial_eval] at h
      exact h.symm
    · simp only [chargedQPLastEvalMatrix,hi,if_false,Matrix.mul_apply,chargedQPLastCoeffMatrix,
        Matrix.transpose_apply,Matrix.vandermonde_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k hk hki
        simp [Ne.symm hki]
      · simp
  rw [he,Matrix.det_mul,chargedQPLastCoeffMatrix_det,Matrix.det_transpose]

/-- The precise low second-block coefficient from weighted poles:
(-P+sum b) multiplies the Vandermonde after replacement by W. -/
theorem chargedQPLowSecondBlock_det (n : ℕ) (P : ℂ)
    (z : Fin (n+1)→ℂ) (hz : Function.Injective z) (b : ℂ→ℝ) :
    let S := Finset.univ.image z
    let R := -C P*X^n+chargedPoleNumerator S b
    (chargedQPLastEvalMatrix n R z).det =
      ((∑ w∈S,(b w:ℂ))-P)*(Matrix.vandermonde z).det := by
  classical
  dsimp only
  let S := Finset.univ.image z
  let R := -C P*X^n+chargedPoleNumerator S b
  have hc : S.card=n+1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_fin]
  have hN := chargedB02PoleNumerator_degree S b
  rw [hc] at hN
  have hneg : (-C P : ℂ[X])=C (-P) := (map_neg _ _).symm
  have hm : (-C P*X^n : ℂ[X]).natDegree≤n := by
    rw [hneg]
    calc
      _ ≤ (X^n : ℂ[X]).natDegree := natDegree_C_mul_le _ _
      _ = n := natDegree_X_pow _
  have hR : R.natDegree≤n := (natDegree_add_le _ _).trans (max_le hm (by omega))
  change (chargedQPLastEvalMatrix n R z).det=_
  rw [chargedQPLastEvalMatrix_det n R hR]
  have ht : (chargedPoleNumerator S b).coeff n=∑ w∈S,(b w:ℂ) := by
    simpa only [hc,show n+1-1=n by omega] using chargedB02PoleNumerator_top S b
  have hcoeff : R.coeff n=(∑ w∈S,(b w:ℂ))-P := by
    dsimp only [R]
    rw [hneg,coeff_add,coeff_C_mul,coeff_X_pow,if_pos rfl,ht,mul_one]
    ring
  rw [hcoeff]

end FQHEResearch
