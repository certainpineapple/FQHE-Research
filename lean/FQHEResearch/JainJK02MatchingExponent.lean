import FQHEResearch.JainJK02MatchingSets
import FQHEResearch.JainJK02Squarefree
import FQHEResearch.ChargedB02QPProductLiftCoeff

open scoped BigOperators
open MvPolynomial
namespace FQHEResearch.JainJK02MatchingExponent
open JainJK02MatchingSets

variable {N : ℕ}

noncomputable def endpointExp (T : Finset (Fin (N+1)×Fin (N+1))) : Fin (N+1)→₀ℕ :=
  ∑ e∈T, (Finsupp.single e.1 1+Finsupp.single e.2 1)

theorem endpointExp_apply (T : Finset (Fin (N+1)×Fin (N+1))) (i : Fin (N+1)) :
    endpointExp T i=∑ e∈T, ((if e.1=i then 1 else 0)+(if e.2=i then 1 else 0)) := by
  simp [endpointExp,Finsupp.finset_sum_apply,Finsupp.single_apply]

/-- In the original unordered nonloop matching each electron
occurs at most once as an endpoint. -/
theorem endpointExp_le_one (T : Finset (Fin (N+1)×Fin (N+1)))
    (hT : disjointEndpoints T) (hloop : ∀ e∈T,e.1≠e.2) (i : Fin (N+1)) :
    endpointExp T i≤1 := by
  classical
  rw [endpointExp_apply]
  by_cases h : ∃ e∈T,e.1=i ∨ e.2=i
  · obtain ⟨e,he,hi⟩:=h
    rw [Finset.sum_eq_single_of_mem e he]
    · rcases hi with h|h
      · have hn : e.2≠i := fun h2=>hloop e he (h.trans h2.symm)
        simp [h,hn]
      · have hn : e.1≠i := fun h1=>hloop e he (h1.trans h.symm)
        simp [h,hn]
    · intro f hf hfe
      obtain ⟨h11,h12,h21,h22⟩:=hT f hf e he hfe
      rcases hi with hi|hi
      · have hf1 : f.1 ≠ i := fun h => h11 (h.trans hi.symm)
        have hf2 : f.2 ≠ i := fun h => h21 (h.trans hi.symm)
        simp [hf1,hf2]
      · have hf1 : f.1 ≠ i := fun h => h12 (h.trans hi.symm)
        have hf2 : f.2 ≠ i := fun h => h22 (h.trans hi.symm)
        simp [hf1,hf2]
  · have hz (e : Fin (N+1)×Fin (N+1)) (he : e∈T) :
        (if e.1=i then 1 else 0)+(if e.2=i then 1 else 0)=0 := by
      have he1 : e.1 ≠ i := fun h1 => h ⟨e,he,Or.inl h1⟩
      have he2 : e.2 ≠ i := fun h2 => h ⟨e,he,Or.inr h2⟩
      simp [he1,he2]
    rw [Finset.sum_eq_zero hz]
    omega

/-- Product of the actual two-endpoint marker monomials, with
all edge weights retained, is one ordinary multivariate
monomial (not a quotient equality). -/
theorem matching_monomial (T : Finset (Fin (N+1)×Fin (N+1)))
    (w : Fin (N+1)×Fin (N+1)→ℂ) :
    (∏ e∈T, C (w e)*X e.1*X e.2)=
      monomial (endpointExp T) (∏ e∈T,w e) := by
  classical
  induction T using Finset.induction_on with
  | empty=>simp [endpointExp]
  | @insert e T he ih=>
    rw [Finset.prod_insert he,ih,Finset.prod_insert he]
    have h : C (w e)*X e.1*X e.2=
        monomial (Finsupp.single e.1 1+Finsupp.single e.2 1) (w e) := by
      change monomial 0 (w e)*monomial (Finsupp.single e.1 1) 1*
        monomial (Finsupp.single e.2 1) 1=_
      rw [MvPolynomial.monomial_mul,MvPolynomial.monomial_mul]
      simp
    rw [h,MvPolynomial.monomial_mul]
    simp [endpointExp,Finset.sum_insert he]

end FQHEResearch.JainJK02MatchingExponent
