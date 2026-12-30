import FQHEResearch.JainA09Width

/-! Paper I, §27. The leading jet can be resolved by the degree
in a smaller set of offsets as well. This implements the separating
functional in the five-to-four step without choosing a dual basis. -/

open MvPolynomial
namespace FQHEResearch.JainA09Jet
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA09Cap
open FQHEResearch.JainA09Slice
open FQHEResearch.JainA09Divisibility
open FQHEResearch.JainA09Width

variable {N M r q u : ℕ} {S T : Finset (Fin (N+1))} {o : Fin (N+1)}

noncomputable abbrev centered (o : Fin (N+1)) (f : P N) := centerMap Finset.univ o f

def order (o : Fin (N+1)) (S : Finset (Fin (N+1))) (d : Fin (N+1) →₀ ℕ) :=
  subsetDegree (S.erase o) d

theorem offset_disjoint (hT : T ⊆ S) (_ho : o ∈ S) :
    ∀ i ∈ Sᶜ, i ∈ T.erase o ↔ o ∈ T.erase o := by
  intro i hi
  have hn : i ∉ T := fun h => Finset.mem_compl.mp hi (hT h)
  simp [hn]

theorem ideal_iff (ho : o ∈ S) (f : P N) (c : ℕ) :
    f ∈ relativeIdeal o S c ↔ ∀ d, coeff d (centered o f) ≠ 0 → c ≤ order o S d := by
  rw [relative_order_iff]
  have hh := support_center_iff (offset_disjoint (Finset.Subset.refl S) ho)
    (centerMap S o f) (fun a => c ≤ a)
  rw [center_complement] at hh
  exact hh.symm

theorem order_insert {i : Fin (N+1)} (hi : i ∉ S) (ho : o ∈ S)
    (d : Fin (N+1) →₀ ℕ) : order o (insert i S) d = d i + order o S d := by
  have hio : i ≠ o := fun h => hi (h.symm ▸ ho)
  simp [order,subsetDegree,Finset.erase_insert_of_ne hio,hi,hio]

/-- Scalar inequalities on both sides of the cut, from one actual
nonzero coefficient, with no singlet assumption on the full state. -/
theorem jet_bounds (ho : o ∈ S) (hT : T ⊆ S) (f : FluxSpace N M)
    (hd : ∃ d, coeff d (centered o f.val) ≠ 0 ∧ order o S d = r ∧ order o T d = q)
    (hout : ∀ d, coeff d (centered o f.val) ≠ 0 → order o S d = r → order o T d = q →
      ∀ i ∉ S, u ≤ order o (insert i S) d) :
    ∀ (U : Finset (Fin (N+1))) (a : ℕ),
      (∀ i ∈ S, i ∈ U ↔ o ∈ U) → (∀ i ∈ Sᶜ, i ∈ U ↔ o ∉ U) →
      Band U a (U.card*M) f.val → (Sᶜ).card*(u-r) + 2*a ≤ U.card*M := by
  let g := slice (T.erase o) q (slice (S.erase o) r (centerMap S o f.val))
  have he : centerMap Sᶜ o g =
      slice (T.erase o) q (slice (S.erase o) r (centered o f.val)) := by
    unfold g centered
    rw [← center_slice (offset_disjoint hT ho),
      ← center_slice (offset_disjoint (Finset.Subset.refl S) ho),center_complement]
  have hn : g ≠ 0 := by
    obtain ⟨d,hd,hs,ht⟩ := hd
    intro hz
    rw [hz,map_zero] at he
    have hc := congrArg (coeff d) he.symm
    unfold order at hs ht
    rw [coeff_slice,if_pos ht,coeff_slice,if_pos hs,coeff_zero] at hc
    exact hd hc
  have hdiv : (∏ i ∈ Sᶜ, diff o i ^ (u-r)) ∣ g := by
    apply outside_factors (by simpa using ho)
    rw [he]
    intro d h i hi
    obtain ⟨ht,h⟩ := slice_support h
    obtain ⟨hs,h⟩ := slice_support h
    have hni := Finset.mem_compl.mp hi
    have hle := hout d h hs ht i hni
    rw [order_insert hni ho,show order o S d = r from hs] at hle
    omega
  intro U a h1 h2 hb
  exact width_bound hn (((hb.center h1).cut _ r).cut _ q) h2 hdiv

end FQHEResearch.JainA09Jet
