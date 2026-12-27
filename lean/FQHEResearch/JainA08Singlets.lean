import FQHEResearch.JainA08OrbitSpan
import FQHEResearch.JainA08Support
import FQHEResearch.JainA08RootCutoff
import FQHEResearch.JainA08OriginOrder
import FQHEResearch.JainA02GlobalRaise

/-! Paper I, §21. The space in the squeezing conjecture uses only the
root, elementary squeezes, orbital symmetrisation and the raising map. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA08Root
open FQHEResearch.JainA08Orbit
open FQHEResearch.JainA08Support
open FQHEResearch.JainA08OriginOrder
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainActualSubsetDegree

variable {N n p : ℕ}

/-- Squeezed orbital span at fixed statistics, intersected with ker L₊.
No clustering, total degree or flux bound is assumed in the definition. -/
noncomputable def squeezedSinglets (h : N+1 = 2*n) (p : ℕ) : Submodule ℂ (P N) :=
  orbitalSpace p (indexedRoot h p) ⊓ LinearMap.ker (raiseLinear Finset.univ)

theorem squeezed_iff (h : N+1 = 2*n) (f : P N) :
    f ∈ squeezedSinglets h p ↔
      (Statistics p f ∧ Supported p (indexedRoot h p) f) ∧ globalRaise f = 0 := by
  rw [← orbitalSpace_iff]
  rfl

theorem squeezed_origin (h : N+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    {f : P N} (hf : f ∈ squeezedSinglets h p)
    (S : Finset (Fin (N+1))) (hS : 2 ≤ S.card) (h5 : S.card ≤ 5) :
    orderAtLeast S (cutoff p S.card) f := by
  have hc : S.card ≤ 2*n := by simpa [h] using S.card_le_univ
  intro d hd
  have hs := allowed_subset (((squeezed_iff h f).mp hf).1.2 d hd) S
  rw [indexed_prefix] at hs
  exact (cutoff_le_prefix_root hn hp hS h5 hc).trans hs

/-- Converse support criterion. The middle lower bounds range over all
subsets, while the last prefix uses the actual single-particle cap. -/
theorem mem_of_orders (h : N+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    {f : P N} (hstat : Statistics p f) (hdeg : ∀ i, degreeOf i f ≤ flux n p)
    (hr : globalRaise f = 0)
    (he : vectorField Finset.univ 1 f = C ((n * flux n p : ℕ) : ℂ) * f)
    (hc : ∀ S : Finset (Fin (N+1)), 2 ≤ S.card → S.card + 2 ≤ 2*n →
      ∀ o ∈ S, f ∈ relativeIdeal o S (subsetMinimum p S.card - S.card)) :
    f ∈ squeezedSinglets h p := by
  refine (squeezed_iff h f).mpr ⟨⟨hstat,?_⟩,hr⟩
  apply supported_of_bounds h hn hp hstat hdeg
  · exact euler_eigen_degree Finset.univ _ _ he
  · intro S hS hsn
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact relative_to_origin ho (hc S hS hsn o ho)

end FQHEResearch.JainA08Singlets
