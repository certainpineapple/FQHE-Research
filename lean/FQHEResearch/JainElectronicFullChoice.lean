import FQHEResearch.JainElectronicChoiceChain

open scoped BigOperators
namespace FQHEResearch.JainElectronicFullChoice
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicExactGlobalCount
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainElectronicCountRegroup
open FQHEResearch.JainElectronicBooleanFrame
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFactor

/-- THE actual projected multivariate coefficient for every Eq7
word equals the finite local-choice sum of its full chain. Unlike
a conditional weighted-chain lemma, the left side is the actual
full q-copy Slater polynomial, with no assumed coefficient
identification. Every sign, vanishing assignment, and common
factor has been retained. -/
theorem actual_coefficient_full_choice (k q : ℕ) (hq : 0<q)
    (s : Fin (k+2) → Bool) :
    MvPolynomial.coeff (exponentVector (requestedExponent q s))
      (shiftedProjectedPolynomial (k+2) q (physicalM (k+2) q)) =
      commonFactor k q*
        ∑ a : Fin (k+2) → LocalChoice q,
          (∏ j,signedLocalWeight q (s j) (a j))*chainKernel k q a := by
  classical
  rw [coefficient_exact_global_count_sum (k+2) q (physicalM (k+2) q) hq
    (requestedExponent q s) (requested_prefix_degree q hq s)]
  have hdet (c : Fin (k+2) → Fin (q+1)) :
      countDet (k+2) q (physicalM (k+2) q) (requestedExponent q s) c =
        ∑ b : Fin (k+2) → Bool,
          if ∀ j,allowed q (s j) (c j) (b j) then
            (∏ j,if b j then (-1 : ℝ) else 1)*commonFactor k q*
              chainKernel k q (fun j => (c j,b j)) else 0 := by
    unfold countDet
    rw [← (orientationEquiv (k+2)).sum_comp]
    change (∑ b : Fin (k+2) → Bool,
      if countMatches c (requestedExponent q s) (fun j => bitPerm (b j)) then
        (orientedMatrix (physicalM (k+2) q) (fun j => (countInput c j : ℝ))
          (fun j => bitPerm (b j))).det else 0)=_
    simp_rw [countMatches_requested,countDet_chain k q hq]
  simp_rw [hdet,Finset.mul_sum]
  let G : ((Fin (k+2) → Fin (q+1)) × (Fin (k+2) → Bool)) → ℝ := fun z =>
    (∏ j,signedCountWeight q (z.1 j)) *
      (if ∀ j,allowed q (s j) (z.1 j) (z.2 j) then
        (∏ j,if z.2 j then (-1 : ℝ) else 1)*commonFactor k q*
          chainKernel k q (fun j => (z.1 j,z.2 j)) else 0)
  change (∑ c : Fin (k+2) → Fin (q+1),∑ b : Fin (k+2) → Bool,G (c,b))=_
  rw [← Fintype.sum_prod_type G]
  rw [← (choicesEquiv (k+2) q).symm.sum_comp]
  change (∑ a : Fin (k+2) → LocalChoice q,
    (∏ j,signedCountWeight q (a j).1)*
      (if ∀ j,allowed q (s j) (a j).1 (a j).2 then
        (∏ j,if (a j).2 then (-1 : ℝ) else 1)*commonFactor k q*
          chainKernel k q (fun j => ((a j).1,(a j).2)) else 0))=_
  apply Finset.sum_congr rfl
  intro a _
  have he : (fun j => ((a j).1,(a j).2))=a := by funext j; exact Prod.eta _
  rw [he]
  by_cases h : ∀ j,allowed q (s j) (a j).1 (a j).2
  · rw [if_pos h]
    have hw : (∏ j,signedLocalWeight q (s j) (a j)) =
        (∏ j,signedCountWeight q (a j).1)*
          (∏ j,if (a j).2 then (-1 : ℝ) else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      simp only [signedLocalWeight,if_pos (h j)]
    rw [hw]
    ring
  · rw [if_neg h,mul_zero]
    obtain ⟨j,hj⟩ := not_forall.mp h
    have hz : (∏ i,signedLocalWeight q (s i) (a i))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [signedLocalWeight,hj])
    rw [hz,zero_mul,mul_zero]

end FQHEResearch.JainElectronicFullChoice
