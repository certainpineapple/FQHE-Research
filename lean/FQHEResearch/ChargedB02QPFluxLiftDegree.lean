import FQHEResearch.ChargedB02QPFluxLowLabelDegree
import FQHEResearch.JainA02FluxBasis

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedQP_lift_degree {q D : ℕ} (i j : Fin (q+1)) (H : ℂ[X])
    (hH : H.natDegree≤D) :
    MvPolynomial.degreeOf i (chargedLiftRow j H) ≤ (if i=j then D else 0) := by
  classical
  have hx (k : ℕ) :
      MvPolynomial.degreeOf i ((MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k)
       ≤ (if i=j then k else 0) := by
    induction k with
    | zero =>
      rw [pow_zero,show (1 : MvPolynomial (Fin (q+1)) ℂ)=MvPolynomial.C (1:ℂ) from
        (map_one (MvPolynomial.C : ℂ→+*MvPolynomial (Fin (q+1)) ℂ)).symm,MvPolynomial.degreeOf_C]
      exact Nat.zero_le _
    | succ k ih =>
      rw [pow_succ]
      apply le_trans (MvPolynomial.degreeOf_mul_le i _ _)
      by_cases he : i=j
      · subst i
        have hk : MvPolynomial.degreeOf j ((MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k)≤k := by
          simpa using ih
        simpa [MvPolynomial.degreeOf_X] using Nat.add_le_add_right hk 1
      · have h0 : MvPolynomial.degreeOf i (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)=0 := by
          simp [MvPolynomial.degreeOf_X,he,Ne.symm he]
        rw [h0,add_zero,if_neg he]
        simpa [he] using ih
  let T : Fin (D+1)→MvPolynomial (Fin (q+1)) ℂ :=
    fun k=>MvPolynomial.C (H.coeff k.val)*(MvPolynomial.X j)^k.val
  have ht (k : Fin (D+1)) :
      MvPolynomial.degreeOf i (T k) ≤ (if i=j then D else 0) := by
    dsimp only [T]
    have h := MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (H.coeff k.val))
      ((MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k.val)
    rw [MvPolynomial.degreeOf_C,zero_add] at h
    apply h.trans (le_trans (hx k.val) _)
    by_cases he : i=j
    · simpa [he] using Nat.le_of_lt_succ k.isLt
    · simp [he]
  have hs (S : Finset (Fin (D+1))) :
      MvPolynomial.degreeOf i (∑ k∈S,T k) ≤ (if i=j then D else 0) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk]
      exact le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (ht k) ih)
  have he := chargedCoefficientPolynomial_reconstruct (d:=D+1) H (by omega)
  have hl : chargedLiftRow j H=∑ k : Fin (D+1),T k := by
    rw [←he]
    simp only [chargedCoefficientPolynomial,chargedLiftRow,eval₂_finset_sum,eval₂_mul,
      eval₂_C,eval₂_pow,eval₂_X,T]
  rw [hl]
  exact hs Finset.univ

theorem chargedQP_product_lift_flux {q D : ℕ} (p : Fin (q+1)→ℂ[X])
    (hp : ∀ j,(p j).natDegree≤D) :
    (∏ j : Fin (q+1),chargedLiftRow j (p j))∈JainA02FluxBasis.FluxSpace q D := by
  classical
  intro i
  have hprod (S : Finset (Fin (q+1))) (hi : i∉S) :
      MvPolynomial.degreeOf i (∏ j∈S,chargedLiftRow j (p j))=0 := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,show (1 : MvPolynomial (Fin (q+1)) ℂ)=MvPolynomial.C (1:ℂ) from
        (map_one (MvPolynomial.C : ℂ→+*MvPolynomial (Fin (q+1)) ℂ)).symm,MvPolynomial.degreeOf_C]
    | @insert j S hj ih =>
      have hne : i≠j := fun e=>hi (e ▸ Finset.mem_insert_self j S)
      have hi' : i∉S := fun hm=>hi (Finset.mem_insert_of_mem hm)
      rw [Finset.prod_insert hj]
      apply Nat.eq_zero_of_le_zero
      have he := MvPolynomial.degreeOf_mul_le i (chargedLiftRow j (p j))
        (∏ l∈S,chargedLiftRow l (p l))
      rw [ih hi',add_zero] at he
      exact he.trans (by simpa [hne] using chargedQP_lift_degree i j (p j) (hp j))
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have he := MvPolynomial.degreeOf_mul_le i (chargedLiftRow i (p i))
    (∏ j∈Finset.univ.erase i,chargedLiftRow j (p j))
  rw [hprod _ (by simp),add_zero] at he
  exact he.trans (by simpa using chargedQP_lift_degree i i (p i) (hp i))

end FQHEResearch
