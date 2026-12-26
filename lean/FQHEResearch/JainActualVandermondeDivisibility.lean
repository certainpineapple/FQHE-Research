import FQHEResearch.JainActualDifferenceLoss
import FQHEResearch.JainDifferenceParity
import FQHEResearch.JainActualPermutationParity
import FQHEResearch.JainVandermondeFactorization

open MvPolynomial Equiv
open scoped BigOperators
namespace FQHEResearch.JainActualVandermondeDivisibility
open FQHEResearch.JainActualDifferenceLoss
open FQHEResearch.JainVanderDifferenceDvd
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainDifferenceParity
open FQHEResearch.JainActualPermutationParity
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainVandermondeFactorization
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainPrimePowersProduct
open FQHEResearch.JainProjectedCoefficient

/-- Physical variable relabeling commutes with the actual ordered
particle equivalence, for swaps. -/
theorem split_rename_swap (t : ℕ) (a b : Fin (t+1) × Bool)
    (P : MvPolynomial (Fin (t+1) × Bool) ℝ) :
    pairSplitEquiv (R:=ℝ) t (MvPolynomial.rename (Equiv.swap a b) P)=
      MvPolynomial.rename (Equiv.swap (particleIndex a) (particleIndex b))
        (pairSplitEquiv (R:=ℝ) t P) := by
  classical
  change MvPolynomial.rename (particleEquiv (t+1))
      (MvPolynomial.rename (Equiv.swap a b) P)=
    MvPolynomial.rename (Equiv.swap (particleIndex a) (particleIndex b))
      (MvPolynomial.rename (particleEquiv (t+1)) P)
  rw [rename_rename,rename_rename]
  have he : (particleEquiv (t+1) : (Fin (t+1) × Bool) → Fin (2*(t+1))) ∘ Equiv.swap a b =
      Equiv.swap (particleIndex a) (particleIndex b) ∘ particleEquiv (t+1) := by
    funext i
    by_cases ha : i=a
    · subst i
      simp [particleEquiv]
    · by_cases hb : i=b
      · subst i
        simp [particleEquiv]
      · have ha' : particleIndex i≠particleIndex a := (particleEquiv (t+1)).injective.ne ha
        have hb' : particleIndex i≠particleIndex b := (particleEquiv (t+1)).injective.ne hb
        simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne ha' hb',particleEquiv]
  rw [he]

/-- Actual pair divisibility restored to q−1 for the genuine
ordinary projected polynomial. This is not just a lower bound
on monomial degree at one coordinate origin. -/
theorem actual_unshifted_pair_power (t q : ℕ) (M : ℝ)
    (a b : Fin (t+1) × Bool) (hne : a≠b) :
    pairDiff (R:=ℝ) a b^(q-1)∣unshiftedProjectedPolynomial (t+1) q M := by
  by_cases hq : 2≤q
  · let E := pairSplitEquiv (R:=ℝ) t
    let P := unshiftedProjectedPolynomial (t+1) q M
    let D := pairDiff (R:=ℝ) a b
    have hne' : particleIndex a≠particleIndex b := (particleEquiv (t+1)).injective.ne hne
    have hdiv : (difference (R:=ℝ) (particleIndex a) (particleIndex b))^(q-2)∣E P := by
      obtain ⟨Q,hQ⟩ := actual_unshifted_difference_loss_two t q M a b hne
      refine ⟨E Q,?_⟩
      change E P=(difference (R:=ℝ) (particleIndex a) (particleIndex b))^(q-2)*E Q
      unfold P
      rw [hQ,map_mul,map_pow,pairSplit_diff]
    have hpar : MvPolynomial.rename (Equiv.swap (particleIndex a) (particleIndex b)) (E P)=
        (-1 : MvPolynomial (Fin ((2*t+1)+1)) ℝ)^(q+1)*E P := by
      rw [← split_rename_swap]
      unfold P
      rw [actual_unshifted_swap_parity _ _ _ _ _ hne,map_mul,map_pow,map_neg,map_one]
      simp [map_pow,map_neg,map_one,E]
    obtain ⟨Q,hQ⟩ := parity_restore (R:=ℝ) (particleIndex a) (particleIndex b) hne' q hq (E P) hdiv hpar
    refine ⟨E.symm Q,E.injective ?_⟩
    rw [map_mul,map_pow,pairSplit_diff,E.apply_symm_apply]
    exact hQ
  · have he : q-1=0 := by omega
    rw [he,pow_zero]
    exact one_dvd _

/-- Distinct unordered physical pairs have nondividing actual
difference factors. -/
theorem physical_pair_not_dvd (t : ℕ) (a b c d : Fin (t+1) × Bool)
    (hab : a≠b) (hcd : c≠d)
    (hordered : ¬(a=c∧b=d)) (hreverse : ¬(a=d∧b=c)) :
    ¬ pairDiff (R:=ℝ) a b∣pairDiff (R:=ℝ) c d := by
  intro h
  let E := pairSplitEquiv (R:=ℝ) t
  obtain ⟨Q,hQ⟩ := h
  have hd : difference (R:=ℝ) (particleIndex a) (particleIndex b)∣
      difference (R:=ℝ) (particleIndex c) (particleIndex d) := by
    refine ⟨E Q,?_⟩
    rw [← pairSplit_diff,← pairSplit_diff]
    change E (pairDiff c d) = E (pairDiff a b) * E Q
    rw [← map_mul,← hQ]
  apply distinct_difference_not_dvd (R:=ℝ) (particleIndex a) (particleIndex b)
    (particleIndex c) (particleIndex d)
    ((particleEquiv (t+1)).injective.ne hab)
    ((particleEquiv (t+1)).injective.ne hcd) _ _ hd
  · intro h
    exact hordered ⟨(particleEquiv (t+1)).injective h.1,(particleEquiv (t+1)).injective h.2⟩
  · intro h
    exact hreverse ⟨(particleEquiv (t+1)).injective h.1,(particleEquiv (t+1)).injective h.2⟩

/-- Actual simultaneous Δ^{q−1} divisibility of the original
ordinary projected Jain polynomial. Each variable difference
is prime, distinct unordered pairs do not divide one another,
and all actual pair powers divide by the previous theorem. -/
theorem actual_unshifted_vandermonde_dvd (t q : ℕ) (M : ℝ) :
    (orderedVandermonde (t+1))^(q-1)∣unshiftedProjectedPolynomial (t+1) q M := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin (t+1) × Bool) ℝ) :=
    pairPoly_noZeroDivisors ℝ (t+1)
  letI : IsDomain (MvPolynomial (Fin (t+1) × Bool) ℝ) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have hfull : orderedVandermonde (t+1)=∏ e : FullEdge (t+1),fullEdgeFactor e := by
    rw [← (orderedEdgeEquiv (t+1)).prod_comp,Fintype.prod_sigma]
    rfl
  rw [hfull,← Finset.prod_pow]
  apply independent_prime_powers_product Finset.univ
  · intro e _
    have hne : e.val.1≠e.val.2 := by intro he; have h:=e.prop; rw [he] at h; omega
    exact pairDiff_prime t e.val.1 e.val.2 hne
  · intro e _ f _ hne
    have he : e.val.1≠e.val.2 := by intro h; have hh:=e.prop; rw [h] at hh; omega
    have hf : f.val.1≠f.val.2 := by intro h; have hh:=f.prop; rw [h] at hh; omega
    apply physical_pair_not_dvd t _ _ _ _ he hf
    · rintro ⟨h1,h2⟩
      exact hne (Subtype.ext (Prod.ext h1 h2))
    · rintro ⟨h1,h2⟩
      have hh1 := e.prop
      have hh2 := f.prop
      rw [h1,h2] at hh1
      omega
  · intro e _
    have he : e.val.1≠e.val.2 := by intro h; have hh:=e.prop; rw [h] at hh; omega
    exact actual_unshifted_pair_power t q M e.val.1 e.val.2 he

/-- Actual shifted quotient can be chosen as particleMonomial
times an ordinary real-coefficient quotient; this keeps the
left endpoint's extra exponent explicitly available. -/
theorem actual_shifted_quotient_exists (t q : ℕ) (M : ℝ) :
    ∃ Q : MvPolynomial (Fin (t+1) × Bool) ℝ,
      shiftedProjectedPolynomial (t+1) q M=
        (orderedVandermonde (t+1))^(q-1)*(particleMonomial (t+1)*Q) := by
  obtain ⟨Q,hQ⟩ := actual_unshifted_vandermonde_dvd t q M
  refine ⟨Q,?_⟩
  rw [shifted_eq_particleMonomial_mul,hQ]
  ring

end FQHEResearch.JainActualVandermondeDivisibility
