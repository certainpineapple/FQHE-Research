import FQHEResearch.JainA08Occupation
import FQHEResearch.JainA08RootBounds
import FQHEResearch.JainA08Squeeze
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Paper I, §21. Translate between bounds on arbitrary labelled
subsets of an exponent and a squeeze path from the closed-shell root. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Support
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA08Root
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainActualSubsetDegree

variable {m n p : ℕ}

/-- Index the same root in the particle type of the polynomial. -/
def indexedRoot (h : m = 2*n) (p : ℕ) : Fin m → ℕ :=
  root n p ∘ Fin.cast h

theorem indexed_prefix (h : m = 2*n) (p k : ℕ) :
    prefixSum (indexedRoot h p) k = prefixSum (root n p) k := by
  subst m
  rfl

theorem allowed_subset {r : Fin m → ℕ} {d : Fin m →₀ ℕ}
    (h : Allowed p r d) (S : Finset (Fin m)) :
    prefixSum r S.card ≤ ∑ i ∈ S, d i := by
  obtain ⟨σ,ha,hpath⟩ := h
  have hS : S.card ≤ m := by simpa using S.card_le_univ
  have hs := prefixSum_le_sum ha.1 (S.map σ.symm.toEmbedding)
  simp only [Finset.card_map,Finset.sum_map,Equiv.coe_toEmbedding,
    Function.comp_apply,Equiv.apply_symm_apply] at hs
  exact (hpath.dominates.2 _ hS).trans hs

theorem supported_degree (h : m = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    {f : MvPolynomial (Fin m) ℂ} (hf : Supported p (indexedRoot h p) f)
    (i : Fin m) : degreeOf i f ≤ flux n p := by
  subst m
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨σ,_,ht⟩ := hf d (mem_support_iff.mp hd)
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact ht.flux_bound (root_le_flux hn hp) j

theorem supported_total (h : m = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    {f : MvPolynomial (Fin m) ℂ} (hf : Supported p (indexedRoot h p) f)
    (d : Fin m →₀ ℕ) (hd : MvPolynomial.coeff d f ≠ 0) :
    (∑ i, d i) = n * flux n p := by
  subst m
  obtain ⟨σ,_,ht⟩ := hf d hd
  have he := ht.dominates.1
  rw [prefix_total, indexed_prefix, prefix_root_total hn hp] at he
  exact (Equiv.sum_comp σ d).symm.trans he

/-- A highest-weight clustered state already comes with all middle
subset bounds from A02. Only its first and last orbitals need the cap. -/
theorem supported_of_bounds (h : m = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    {f : MvPolynomial (Fin m) ℂ} (hstat : Statistics p f)
    (hdeg : ∀ i, degreeOf i f ≤ flux n p)
    (htot : ∀ d, MvPolynomial.coeff d f ≠ 0 → (∑ i, d i) = n * flux n p)
    (hb : ∀ S : Finset (Fin m), 2 ≤ S.card → S.card + 2 ≤ 2*n →
      ∀ d, MvPolynomial.coeff d f ≠ 0 → subsetMinimum p S.card - S.card ≤ ∑ i ∈ S, d i) :
    Supported p (indexedRoot h p) f := by
  subst m
  intro d hd
  let σ := Tuple.sort (d : Fin (2*n) → ℕ)
  have ha := sorted_legal hp hstat hd
  refine ⟨σ,ha,(reachable_iff_dominates (root_legal hn hp) ha).mpr ?_⟩
  apply dominates_root hn hp
  · exact (Equiv.sum_comp σ d).trans (htot d hd)
  · intro i
    exact (monomial_le_degreeOf (σ i) (mem_support_iff.mpr hd)).trans (hdeg _)
  · intro k hk hkn
    let b : Fin (2*n) := ⟨k,by omega⟩
    let S := (Finset.Iio b).map σ.toEmbedding
    have hc : S.card = k := by rw [Finset.card_map,Fin.card_Iio]
    have hs := hb S (by omega) (by omega) d hd
    rw [hc] at hs
    change _ ≤ prefixSum (d ∘ σ) b.val
    rw [prefixSum_eq_Iio]
    simpa only [S,Finset.sum_map,Equiv.coe_toEmbedding,Function.comp_apply] using hs

end FQHEResearch.JainA08Support
