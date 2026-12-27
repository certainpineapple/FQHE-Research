import FQHEResearch.ChargedComponentDeltaDegree
import FQHEResearch.JainA02DegreeBudget
import FQHEResearch.ChargedDoubleCopyComponent
import FQHEResearch.ChargedResidueInjectivity

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedDegreeOf_mul_eq {n : ℕ} (i : Fin (n+1))
    (p R : MvPolynomial (Fin (n+1)) ℂ) (hp : p≠0) (hR : R≠0) :
    MvPolynomial.degreeOf i (p*R)=MvPolynomial.degreeOf i p+MvPolynomial.degreeOf i R := by
  exact JainA02DegreeBudget.degree_mul_exact i p R hp hR

theorem chargedComponent_quotient_degree {a n : ℕ}
    (Q : (Fin (n+1)→Fin 2 × Fin a)→ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (hQ : ∀ ε,chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε)
    (ha : 0<a) :
    (a<n+1 → R=0) ∧ chargedResidueBound (a-(n+1)) R := by
  have hb (ε : Fin (n+1)→Fin 2) (i : Fin (n+1)) (h : R ε≠0) :
      n+MvPolynomial.degreeOf i (R ε)≤a-1 := by
    have hd := chargedComponent_degree_bound Q ε i
    rw [hQ,chargedDegreeOf_mul_eq i _ _ (chargedVandermonde_nonzero _) h] at hd
    exact (Nat.add_le_add_right (chargedVandermonde_degree_lower i) _).trans hd
  constructor
  · intro h
    funext ε
    by_contra hz
    have hb' := hb ε 0 hz
    omega
  · intro ε i
    by_cases hz : R ε=0
    · simp [hz]
    · have hb' := hb ε i hz
      omega

theorem chargedComponent_quotient_residue_zero {a n : ℕ} (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (weights : ℂ→ℝ) (hp : ∀ w∈S,0<weights w)
    (Q : (Fin (n+1)→Fin 2 × Fin a)→ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (hQ : ∀ ε,chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε)
    (hc : a<n+1 ∨ a-(n+1)+2≤S.card)
    (hzero : (∑ u : Fin (n+1)→Fin 2 × Fin a, MvPolynomial.C (Q u)*
      chargedClearedRowsApply κ (chargedCenterProduct S) (chargedPoleNumerator S weights)
        u (List.finRange (n+1))
        ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2))=0) : Q=0 := by
  by_cases ha : a=0
  · subst a
    funext u
    exact Fin.elim0 (u 0).2
  have hd := chargedComponent_quotient_degree Q R hQ (Nat.pos_of_ne_zero ha)
  have hR : R=0 := by
    rcases hc with hsmall|hcard
    · exact hd.1 hsmall
    · rw [chargedClearedPhysical_eq_residue κ _ _ Q R hQ] at hzero
      exact chargedResidueProjection_injective κ hκ (a-(n+1)) n S weights hp hcard R hd.2 hzero
  apply chargedComponent_all_zero Q
  intro ε
  rw [hQ,hR]
  simp

end FQHEResearch
