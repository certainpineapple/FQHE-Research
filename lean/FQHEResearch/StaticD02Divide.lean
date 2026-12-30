import FQHEResearch.StaticD02Components

/-! Recovering the bounded tensor after dividing out all pair differences. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def assemble (m : ℕ) (P : Color n → Poly n) : Table n m :=
  fun r => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => (r i).2.val))
    (P (fun i => (r i).1))

theorem component_assemble (P : Color (q+1) → Poly (q+1)) (hp : chargedResidueBound (m+1) P)
    (β : Color (q+1)) : component (assemble m P) β = P β := by
  classical
  ext d
  by_cases hd : ∀ i, d i ≤ m + 1
  · let r : Fin (q+1) → Label m := fun i => (β i, ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
    have he : Finsupp.equivFunOnFinite.symm (fun i => (r i).2.val) = d :=
      Finsupp.equivFunOnFinite.symm_apply_apply d
    rw [← he]
    exact chargedComponent_coeff (assemble m P) r
  · obtain ⟨i,hi⟩ := not_forall.mp hd
    have hz (f : Poly (q+1)) (hf : MvPolynomial.degreeOf i f ≤ m+1) :
        MvPolynomial.coeff d f = 0 := by
      by_contra h
      exact hi ((MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr h)).trans hf)
    rw [hz _ (hp β i), hz]
    exact chargedComponent_degree_bound (assemble m P) β i

theorem divide_J (T : Table (q+1) (q+m))
    (h : ∀ β (i j : Fin (q+1)), i < j →
      MvPolynomial.rename (chargedCollapse i j) (component T β) = 0) :
    ∃ U : Table (q+1) m, J q m U = T := by
  have hd (β : Color (q+1)) : chargedVandermonde ∣ component T β :=
    chargedVandermonde_dvd_of_coincidences _ (h β)
  choose P hp using hd
  have hb := (chargedComponent_quotient_degree T P hp (by omega)).2
  rw [show q + m + 2 - (q+1) = m + 1 by omega] at hb
  refine ⟨assemble m P, components_ext fun β => ?_⟩
  rw [component_J, component_assemble P hb, hp]

end
end FQHEResearch.StaticD02
