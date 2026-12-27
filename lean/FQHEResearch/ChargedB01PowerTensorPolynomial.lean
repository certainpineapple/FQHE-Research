import FQHEResearch.ChargedB01PowerTensorCoeff
import FQHEResearch.ChargedB02QPPhysicalTensorPolynomial

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Actual full product-basis orthogonal projection polynomial:
every allowed sphere basis coefficient is the product of actual
one-particle projected amplitudes, summed over signed Slater
and Jastrow monomial tensors. -/
noncomputable def chargedPowerPhysicalTensorPolynomial {I : Type*} [Fintype I] {power q D : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (W : I→ℕ→Fin (D+1)→ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  ∑ j : Fin (q+1)→Fin (D+1),MvPolynomial.monomial
    (chargedExponentVector (fun i=>(j i).val)) (chargedPowerPhysicalTensorCoeff (power:=power) T W j)

theorem chargedPowerPhysicalTensorPolynomial_scaled {I : Type*} [Fintype I] {power q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : power*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D)
    (W : I→ℕ→Fin (D+1)→ℂ) (z : ℂ)
    (hW : ∀ r k j,k≤P→z*W r k j=
      (chargedQPRowAction (A r) (B r) (C r) (X^k)).coeff j.val) :
    MvPolynomial.C (z^(q+1))*chargedPowerPhysicalTensorPolynomial (power:=power) T W=
      chargedQPProjectOnList A B C T l
        ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^power) := by
  classical
  let Q := chargedQPProjectOnList A B C T l
    ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^power)
  have hQ := chargedPowerProjectOnList_delta_flux A B C T l hn hall hP hrow
  ext d
  unfold chargedPowerPhysicalTensorPolynomial
  simp only [Finset.mul_sum,MvPolynomial.C_mul_monomial,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases h : ∀ i,d i≤D
  · let j : Fin (q+1)→Fin (D+1) := fun i=>⟨d i,by have hi:=h i; omega⟩
    have he : chargedExponentVector (fun i=>(j i).val)=d := by ext i; rfl
    rw [Finset.sum_eq_single j]
    · simp only [he,if_pos rfl]
      simpa only [he] using chargedPowerPhysicalTensorCoeff_scaled A B C T l hn hall hP hrow W z hW j
    · intro j' hj' hne
      have hne' : chargedExponentVector (fun i=>(j' i).val)≠d := by
        intro hh
        apply hne
        have hf := Finsupp.equivFunOnFinite.symm.injective (hh.trans he.symm)
        funext i
        exact Fin.ext (congrFun hf i)
      simp [hne',Ne.symm hne']
    · simp
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : MvPolynomial.coeff d Q=0 := by
      by_contra hh
      have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hh)
      exact hi (hle.trans (hQ i))
    change _=MvPolynomial.coeff d Q
    rw [hz]
    apply Finset.sum_eq_zero
    intro j hj
    have he : chargedExponentVector (fun l=>(j l).val)≠d := by
      intro hh
      have hv := congrArg (fun e : Fin (q+1)→₀ℕ=>e i) hh
      change (j i).val=d i at hv
      exact hi (by rw [←hv]; exact Nat.le_of_lt_succ (j i).isLt)
    simp [he,Ne.symm he]


end FQHEResearch
