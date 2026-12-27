import FQHEResearch.ChargedComponentRename
import FQHEResearch.ChargedPhysicalLinearMap

namespace FQHEResearch
open scoped BigOperators

theorem chargedComponent_coeff {a q : ℕ} (Q : (Fin q→Fin 2 × Fin a)→ℂ)
    (u : Fin q→Fin 2 × Fin a) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i=>(u i).2.val))
      (chargedComponentMvPolynomial Q (fun i=>(u i).1)) = Q u := by
  classical
  unfold chargedComponentMvPolynomial
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single u]
  · simp
  · intro r hr hne
    by_cases hcolor : ∀ i,(r i).1=(u i).1
    · have hexp : Finsupp.equivFunOnFinite.symm (fun i=>(r i).2.val) ≠
          Finsupp.equivFunOnFinite.symm (fun i=>(u i).2.val) := by
        intro h
        apply hne
        funext i
        apply Prod.ext (hcolor i)
        apply Fin.ext
        exact congrFun (Finsupp.equivFunOnFinite.symm.injective h) i
      simp [MvPolynomial.coeff_monomial,hcolor,hexp,Ne.symm hexp]
    · simp [hcolor]
  · intro hu
    exact False.elim (hu (Finset.mem_univ _))

theorem chargedComponent_all_zero {a q : ℕ} (Q : (Fin q→Fin 2 × Fin a)→ℂ)
    (hQ : ∀ ε, chargedComponentMvPolynomial Q ε=0) : Q=0 := by
  funext u
  rw [←chargedComponent_coeff Q u,hQ]
  simp

end FQHEResearch
