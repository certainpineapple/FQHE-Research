import FQHEResearch.JainElectronicSaturation
import FQHEResearch.JainPrefixLeading

open scoped BigOperators
namespace FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainPrefixSaturation
open FQHEResearch.JainRowSaturation
open FQHEResearch.JainSlaterFrame

def vandSubset {n : ℕ} (S : Finset (Fin n × Bool))
    (π : Equiv.Perm (Fin n × Bool)) : Finset ℕ :=
  S.map ⟨fun c => exponentLabel (π c),fun _ _ h =>
    π.injective (exponentLabel_injective n h)⟩

def rowSubset {n : ℕ} (S : Finset (Fin n × Bool))
    (σ : Equiv.Perm (Fin n × Bool)) : Finset ℕ :=
  S.map ⟨fun c => sortedRowIndex (σ c),fun _ _ h =>
    σ.injective (sortedRowIndex_injective n h)⟩

def subsetMinimum (q k : ℕ) : ℕ :=
  q*(∑ i ∈ Finset.range k,i)+∑ i ∈ Finset.range k,shiftedRow i

/-- Actual Eq11 after adding one exponent per particle. Every
matching term and every finite particle subset obeys the original
sum of q Vandermonde minima plus the sorted row minima. -/
theorem matching_subset_degree {n q : ℕ} (S : Finset (Fin n × Bool))
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) (h : ∀ c,shiftedOutput π σ c=m c) :
    subsetMinimum q S.card≤∑ c ∈ S,m c := by
  have hV (f : Fin q) :
      (∑ i ∈ Finset.range S.card,i)≤∑ i ∈ vandSubset S (π f),i := by
    exact (minimum_exponents _ _ (by simp [vandSubset])).1
  have hR :
      (∑ i ∈ Finset.range S.card,shiftedRow i)≤∑ i ∈ rowSubset S σ,shiftedRow i := by
    exact (cutoff_swap shiftedRow shiftedRow_monotone _ _ (by simp [rowSubset])).1
  have hVS := Finset.sum_le_sum (fun f (_ : f∈Finset.univ) => hV f)
  calc
    subsetMinimum q S.card =
        (∑ _f : Fin q,∑ i ∈ Finset.range S.card,i)+
          ∑ i ∈ Finset.range S.card,shiftedRow i := by
      simp [subsetMinimum]
    _ ≤ (∑ f : Fin q,∑ i ∈ vandSubset S (π f),i)+
        ∑ i ∈ rowSubset S σ,shiftedRow i := add_le_add hVS hR
    _ = ∑ c ∈ S,shiftedOutput π σ c := by
      simp only [vandSubset,rowSubset,Finset.sum_map,Function.Embedding.coeFn_mk,
        sortedRowIndex_weight,shiftedOutput,inputExponent,Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun c _ => h c)

/-- Nonzero ACTUAL polynomial coefficient implies at least one
matching determinant term, so the subset degree bound is inherited
by every nonzero coefficient, not assumed for a quotient. -/
theorem actual_coeff_subset_degree (n q : ℕ) (M : ℝ)
    (m : Fin n × Bool → ℕ) (S : Finset (Fin n × Bool))
    (hnon : MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M)≠0) :
    subsetMinimum q S.card≤∑ c ∈ S,m c := by
  classical
  have hex : ∃ (π : Fin q → Equiv.Perm (Fin n × Bool))
      (σ : Equiv.Perm (Fin n × Bool)), ∀ c,shiftedOutput π σ c=m c := by
    by_contra hn
    apply hnon
    rw [shiftedProjected_coeff]
    apply Finset.sum_eq_zero
    intro π _
    apply Finset.sum_eq_zero
    intro σ _
    exact if_neg (fun h => hn ⟨π,σ,h⟩)
  obtain ⟨π,σ,h⟩ := hex
  exact matching_subset_degree S π σ m h

end FQHEResearch.JainActualSubsetDegree
