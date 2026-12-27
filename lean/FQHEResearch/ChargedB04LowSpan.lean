import FQHEResearch.ChargedB04Row

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

noncomputable def mult (j : ℕ) : Row := (X^j,0,0)
noncomputable def diff (j : ℕ) : Row := (0,X^j,0)
noncomputable def boundary (P m : ℕ) : Row := (-C (P:ℂ)*X^(m+1),X^(m+2),0)

abbrev Low (m : ℕ) := Fin (m+2) ⊕ Fin (m+2)

noncomputable def low (P m : ℕ) (i : Low m) : Row :=
  (chargedQPEq6LowA (m+1) (P:ℂ) i,chargedQPEq6LowB (m+1) i,0)

theorem low_diff (P m : ℕ) (j : Fin (m+2)) :
    low P m (.inl j) = diff j.val := rfl

theorem low_mult (P m : ℕ) (j : Fin (m+1)) :
    low P m (.inr j.castSucc) = mult j.val := by
  simp [low,chargedQPEq6LowA,chargedQPEq6LowB,mult]

theorem low_last (P m : ℕ) :
    low P m (.inr (Fin.last (m+1))) = boundary P m := by
  simp [low,chargedQPEq6LowA,chargedQPEq6LowB,boundary]

private theorem action_coeff (A B : ℂ[X]) (k j : ℕ) :
    (action (A,B,0) (X^k)).coeff (j+k) = A.coeff j + (k:ℂ)*B.coeff (j+1) := by
  cases k with
  | zero => simp [action,chargedQPRowAction]
  | succ k =>
    simp only [action,chargedQPRowAction,zero_mul,add_zero,derivative_X_pow,Nat.succ_sub_one]
    rw [coeff_add,coeff_mul_X_pow,←mul_assoc,show j+(k+1)=j+1+k by omega,coeff_mul_X_pow]
    rw [coeff_mul_C,mul_comm (B.coeff _)]

/-- Acting on the two largest input monomials already forces both
degree bounds and the coupled top coefficients of the low shells. -/
theorem low_bounds {P m : ℕ} (hP : 1 ≤ P) (A B : ℂ[X]) (h : Valid P m (A,B,0)) :
    chargedCoeffBound (m+2) A ∧ chargedCoeffBound (m+3) B ∧
    A.coeff (m+1) = -(P:ℂ)*B.coeff (m+2) := by
  have eq (k j : ℕ) (hk : k≤P) (hj : P+m < j+k) :
      A.coeff j + (k:ℂ)*B.coeff (j+1) = 0 := by
    rw [←action_coeff]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h k hk) hj)
  have hz (j : ℕ) (hj : m+2 ≤ j) : A.coeff j=0 ∧ B.coeff (j+1)=0 := by
    have h1 := eq P j le_rfl (by omega)
    have h2 := eq (P-1) j (by omega) (by omega)
    rw [Nat.cast_sub hP,Nat.cast_one] at h2
    have hb : B.coeff (j+1)=0 := by linear_combination h1-h2
    rw [hb,mul_zero,add_zero] at h1
    exact ⟨h1,hb⟩
  refine ⟨fun j hj=>(hz j hj).1,?_,?_⟩
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact (hz j (by omega)).2
  · rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (eq P (m+1) le_rfl (by omega))

/-- Any bounded first-order difference is killed by a row functional
vanishing on the occupied lower shells. In particular one can choose
arbitrary physical lifts, without an extra assumption of covariance. -/
theorem low_span {M : Type*} [AddCommGroup M] [Module ℂ M]
    {P m : ℕ} (hP : 1 ≤ P) (ℓ : Row →ₗ[ℂ] M)
    (hℓ : ∀ i : Low m, ℓ (low P m i)=0) (d : Row)
    (hd : Valid P m d) (ht : d.2.2=0) : ℓ d = 0 := by
  rcases d with ⟨A,B,F⟩
  change F=0 at ht
  subst F
  obtain ⟨hA,hB,hAB⟩ := low_bounds hP A B hd
  have he : (A,B,(0 : ℂ[X])) =
      (∑ j : Fin (m+1), A.coeff j.val • mult j.val) +
      (∑ j : Fin (m+2), B.coeff j.val • diff j.val) +
      B.coeff (m+2) • boundary P m := by
    have ha := chargedCoefficientPolynomial_reconstruct_bound (by omega) A hA
    have hb := chargedCoefficientPolynomial_reconstruct_bound (by omega) B hB
    rw [chargedCoefficientPolynomial,Fin.sum_univ_castSucc] at ha hb
    simp only [Fin.coe_castSucc,Fin.val_last,hAB] at ha hb
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,mult,diff,boundary,smul_zero,
        Finset.sum_const_zero,add_zero,smul_eq_C_mul]
      refine ha.symm.trans ?_
      rw [map_mul,map_neg]
      ring
    · simpa only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,Prod.fst_add,Prod.fst_sum,
        Prod.smul_fst,mult,diff,boundary,smul_zero,Finset.sum_const_zero,zero_add,smul_eq_C_mul]
        using hb.symm
    · simp [Prod.snd_sum,mult,diff,boundary]
  rw [he,map_add,map_add,map_sum,map_sum,map_smul,←low_last,hℓ]
  simp only [←low_mult P m,←low_diff P m,map_smul,hℓ,smul_zero,Finset.sum_const_zero,add_zero]

end FQHEResearch.SingleQP
