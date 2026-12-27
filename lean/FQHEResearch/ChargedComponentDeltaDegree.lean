import FQHEResearch.ChargedComponentRecovery
import FQHEResearch.ChargedVandermondeExpansion
import FQHEResearch.ChargedResidueDegree

namespace FQHEResearch
open scoped BigOperators

theorem chargedVandermonde_perm_coeff {q : ℕ} (π : Equiv.Perm (Fin q)) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i=>(π i).val))
      (chargedVandermonde : MvPolynomial (Fin q) ℂ) = ((Equiv.Perm.sign π : ℤ):ℂ) := by
  classical
  rw [chargedVandermonde_perm_expansion]
  simp_rw [chargedExponentMonomial]
  simp only [MvPolynomial.coeff_sum,chargedExponentVector]
  rw [Finset.sum_eq_single π]
  · simp
  · intro τ hτ hne
    have he : Finsupp.equivFunOnFinite.symm (fun i=>(τ i).val) ≠
        Finsupp.equivFunOnFinite.symm (fun i=>(π i).val) := by
      intro h
      apply hne
      apply Equiv.ext; intro i
      apply Fin.ext
      exact congrFun (Finsupp.equivFunOnFinite.symm.injective h) i
    simp [MvPolynomial.coeff_monomial,he,Ne.symm he]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem chargedVandermonde_perm_coeff_ne_zero {q : ℕ} (π : Equiv.Perm (Fin q)) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i=>(π i).val))
      (chargedVandermonde : MvPolynomial (Fin q) ℂ) ≠ 0 := by
  rw [chargedVandermonde_perm_coeff]
  exact_mod_cast (Units.ne_zero (Equiv.Perm.sign π))

theorem chargedVandermonde_nonzero (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin q) ℂ)≠0 := by
  intro h
  have he := chargedVandermonde_perm_coeff_ne_zero (1 : Equiv.Perm (Fin q))
  rw [h,MvPolynomial.coeff_zero] at he
  exact he rfl

/-- Lower bound suffices for original quotient degree: use a literal determinant
coefficient placing maximal exponent in the specified coordinate. -/
theorem chargedVandermonde_degree_lower {n : ℕ} (i : Fin (n+1)) :
    n≤MvPolynomial.degreeOf i (chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ) := by
  classical
  let π : Equiv.Perm (Fin (n+1)) := Equiv.swap i (Fin.last n)
  let d := Finsupp.equivFunOnFinite.symm (fun j=>(π j).val)
  have hmem : d∈(chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ).support :=
    MvPolynomial.mem_support_iff.mpr (chargedVandermonde_perm_coeff_ne_zero π)
  have hdeg := MvPolynomial.monomial_le_degreeOf i hmem
  have he : d i=n := by
    calc
      d i=(π i).val := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin (n+1)=>(π j).val)) i
      _=n := by simp [π]
  rw [he] at hdeg
  exact hdeg

theorem chargedComponent_degree_bound {a n : ℕ}
    (Q : (Fin (n+1)→Fin 2 × Fin a)→ℂ) (ε : Fin (n+1)→Fin 2)
    (i : Fin (n+1)) :
    MvPolynomial.degreeOf i (chargedComponentMvPolynomial Q ε)≤a-1 := by
  classical
  unfold chargedComponentMvPolynomial
  apply chargedDegreeOf_sum_bound
  intro u hu
  by_cases hc : (if ∀ j,(u j).1=ε j then Q u else 0) = 0
  · simp [hc]
  · rw [MvPolynomial.degreeOf_monomial_eq]
    · change (u i).2.val≤a-1
      omega
    · exact hc

end FQHEResearch
