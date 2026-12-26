import FQHEResearch.JainA02CompactEq14Degree
import FQHEResearch.JainA02FiveResidualActual
import FQHEResearch.JainA02ResidualDetector

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FirstPairPhysical
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeSpecialization
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02FiveResidualActual
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02CompactPairing
open FQHEResearch.JainA02CompactEq14
open FQHEResearch.JainA02CompactEq14Degree
open FQHEResearch.JainA02Eq14Symmetry
open FQHEResearch.JainA02CollapseDegree
open FQHEResearch.JainA02ResidualDetector

/-- True residual polynomial conditions after dividing Δ^(p−1)
from an LLL H0 zero mode. No A03, degree-rank or dimension
assumption. The angular projection bridge must supply these. -/
structure FirstResidual {N : ℕ} (n : ℕ) (P₀ : P N) : Prop where
  physicalCount : N+1=2*n
  sym : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ P₀=P₀
  degree : ∀ i,MvPolynomial.degreeOf i P₀≤3*n-3
  cluster3 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 3 → o ∈ S → P₀ ∈ relativeIdeal o S 2
  cluster4 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 4 → o ∈ S → P₀ ∈ relativeIdeal o S 6
  cluster5 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 5 → o ∈ S → P₀ ∈ relativeIdeal o S 11

/-- Preimage of a target variable under the actual compact
pair assignment. -/
def preFiber {I J : Type*} [Fintype I] [DecidableEq J] (f : I→J) (a : J) : Finset I :=
  Finset.univ.filter (fun i=>f i=a)

theorem preFiber_disjoint {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I→J) (a b : J) (hne : a≠b) :
    Disjoint (preFiber f a) (preFiber f b) := by
  classical
  rw [Finset.disjoint_left]
  intro i ha hb
  exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem preFiber_union_card {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (f : I→J) (a b : J) (hne : a≠b) :
    (preFiber f a∪preFiber f b).card=(preFiber f a).card+(preFiber f b).card :=
  Finset.card_union_of_disjoint (preFiber_disjoint f a b hne)

/-- Physical two-group relative condition attaches literally
to the compact assignment with actual fiber cardinality sum. -/
theorem compact_two_factor {N k s c : ℕ} (f : Fin (N+1)→Fin k⊕Fin s)
    (a b : Fin k⊕Fin s) (hne : a≠b)
    (P₀ : P N) (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (hS : S=preFiber f a∪preFiber f b) (ho : o∈S)
    (hP : P₀∈relativeIdeal o S c) :
    (MvPolynomial.X b-MvPolynomial.X a : RPoly k s)^c∣MvPolynomial.rename f P₀ := by
  apply two_group_rename_dvd f S o a b _ _ c P₀ hP
  · rw [hS] at ho
    simpa [preFiber] using ho
  · intro i hi
    rw [hS] at hi
    simpa [preFiber] using hi

/-- Full compact particle restriction from an actual maximal
pairing, with exact double/single fibers and physical relative
constraints, yields every required center/mixed Eq14 power. -/
theorem compact_pair_center_powers {N n k s : ℕ} (ρ : Fin (N+1)→Fin (N+1))
    (hρ : validPairing ρ) (hk : pairCount ρ=k) (hs : singleCount ρ=s)
    (P₀ : P N) (hP : FirstResidual n P₀) :
    let f := compactMap ρ hρ k s hk hs
    let F := MvPolynomial.rename f P₀
    (∀ e : FQHEResearch.JainA02Eq15Product.CenterEdge k,
      (MvPolynomial.X (Sum.inl e.val.2)-MvPolynomial.X (Sum.inl e.val.1) : RPoly k s)^6∣F) ∧
    (∀ a : Fin k,∀ t : Fin s,
      (MvPolynomial.X (Sum.inl a)-MvPolynomial.X (Sum.inr t) : RPoly k s)^2∣F) := by
  classical
  let f:=compactMap ρ hρ k s hk hs
  have hc (a : Fin k) : (preFiber f (Sum.inl a)).card=2 := by
    unfold preFiber f
    rw [compact_fiber,← pairSize,compact_center_size]
  have hsingle (t : Fin s) : (preFiber f (Sum.inr t)).card=1 := by
    unfold preFiber f
    rw [compact_fiber,← pairSize,compact_single_size]
  constructor
  · intro e
    let a : Fin k⊕Fin s := Sum.inl e.val.1
    let b : Fin k⊕Fin s := Sum.inl e.val.2
    have hn : a≠b := by intro h; have he:=e.prop; rw [Sum.inl.inj h] at he; omega
    let S := preFiber f a∪preFiber f b
    have hcard : S.card=4 := by unfold S; rw [preFiber_union_card f a b hn,hc,hc]
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    exact compact_two_factor f a b hn P₀ S o rfl ho (hP.cluster4 S o hcard ho)
  · intro a t
    let u : Fin k⊕Fin s := Sum.inr t
    let v : Fin k⊕Fin s := Sum.inl a
    have hn : u≠v := by simp [u,v]
    let S := preFiber f u∪preFiber f v
    have hcard : S.card=3 := by unfold S; rw [preFiber_union_card f u v hn,hsingle,hc]
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    exact compact_two_factor f u v hn P₀ S o rfl ho (hP.cluster3 S o hcard ho)

/-- Exact five-particle physical input for the grouped
Eq14 residual cancellation. The three target fibers are
two, two, one; no spectator has been silently omitted. -/
theorem compact_five_shift {N n k s : ℕ} (ρ : Fin (N+1)→Fin (N+1))
    (hρ : validPairing ρ) (hk : pairCount ρ=k) (hs : singleCount ρ=s)
    (P₀ : P N) (hP : FirstResidual n P₀) (a b : Fin k) (t : Fin s) (hne : a≠b) :
    (Polynomial.X : Polynomial (RPoly k s))^11∣
      fiveShift a b t (MvPolynomial.rename (compactMap ρ hρ k s hk hs) P₀) := by
  classical
  let f:=compactMap ρ hρ k s hk hs
  let A:=preFiber f (Sum.inl a)
  let B:=preFiber f (Sum.inl b)
  let D:=preFiber f (Sum.inr t)
  let S:=A∪B∪D
  have hc (a : Fin k) : (preFiber f (Sum.inl a)).card=2 := by
    unfold preFiber f
    rw [compact_fiber,← pairSize,compact_center_size]
  have hsingle : D.card=1 := by unfold D preFiber f; rw [compact_fiber,← pairSize,compact_single_size]
  have hd1 : Disjoint A B := preFiber_disjoint f _ _ (by simp [hne])
  have hd2 : Disjoint (A∪B) D := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hh : f i=Sum.inr t := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_union.mp hi with hi|hi
    · have he : f i=Sum.inl a := (Finset.mem_filter.mp hi).2; rw [hh] at he; contradiction
    · have he : f i=Sum.inl b := (Finset.mem_filter.mp hi).2; rw [hh] at he; contradiction
  have hcard : S.card=5 := by
    unfold S
    rw [Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1,hsingle]
    change (preFiber f (Sum.inl a)).card+(preFiber f (Sum.inl b)).card+1=5
    rw [hc,hc]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hmem (i : Fin (N+1)) (hi : i∈S) : insideTriple a b t (f i) := by
    simpa [S,A,B,D,preFiber,insideTriple,or_assoc] using hi
  exact five_relative_shift_dvd f S o a b t (hmem o ho) hmem P₀ (hP.cluster5 S o hcard ho)

end FQHEResearch.JainA02FirstPairPhysical
