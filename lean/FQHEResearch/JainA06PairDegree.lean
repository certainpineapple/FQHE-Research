import FQHEResearch.JainA06Grade
import FQHEResearch.JainA05PairMap

/-! §13. Total degrees of pair restrictions, allowing the four-particle
residual to be constrained on triples only. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02MaximalPairs JainA02CompactPairing JainA02CompactEq14
open JainA02Eq15Product JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02FirstPairPhysical JainA02FirstPairResidual JainA05PairMap
open JainA02RestrictionOrbit JainA02GlobalRaise

variable {n d k s : ℕ}

def Clusters (f : P n) (a t : ℕ) : Prop :=
  ∀ (S : Finset (Fin (n+1))) (o : Fin (n+1)),
    S.card = a → o ∈ S → f ∈ relativeIdeal o S t

structure SymPeak (f : P n) (d : ℕ) : Prop where
  sym : ∀ σ : Equiv.Perm (Fin (n+1)), rename σ f = f
  raised : globalRaise f = 0
  grade : IsHomogeneous f d

theorem center_card (k : ℕ) : Fintype.card (CenterEdge k) = k.choose 2 := by
  cases k with
  | zero => exact Fintype.card_eq_zero_iff.mpr ⟨fun e => Fin.elim0 e.val.1⟩
  | succ k =>
    simpa [CenterEdge,JainA02Eq14Factors.Edge] using
      JainA02DeltaRelativeMinimum.internal_edge_card (Finset.univ : Finset (Fin (k+1)))

theorem diff_prod_grade {I J : Type} [Fintype J] (a b : J → I) (d : ℕ) :
    IsHomogeneous (∏ j, (X (a j) - X (b j) : MvPolynomial I ℂ)^d)
      (Fintype.card J*d) := by
  simpa using IsHomogeneous.prod Finset.univ
    (fun j => (X (a j)-X (b j) : MvPolynomial I ℂ)^d)
    (fun _ => 1*d) (fun _ _ => ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)).pow d)

def pairDegree (k s : ℕ) := k.choose 2*6 + k*s*2 + s.choose 2*2

theorem pair_grade (k s : ℕ) : IsHomogeneous (Eq14GroupedFactor k s) (pairDegree k s) := by
  unfold Eq14GroupedFactor pairDegree
  have hc := diff_prod_grade (I:=Fin k ⊕ Fin s)
    (fun e : CenterEdge k => Sum.inl e.val.2) (fun e => Sum.inl e.val.1) 6
  have hm := diff_prod_grade (I:=Fin k ⊕ Fin s)
    (fun e : Fin k × Fin s => Sum.inl e.1) (fun e => Sum.inr e.2) 2
  have hs := diff_prod_grade (I:=Fin k ⊕ Fin s)
    (fun e : CenterEdge s => Sum.inr e.val.2) (fun e => Sum.inr e.val.1) 2
  simpa only [center_card,Fintype.card_prod,Fintype.card_fin] using (hc.mul hm).mul hs

theorem triple_mixed {f : P n} (h3 : Clusters f 3 2)
    {ρ : Fin (n+1) → Fin k ⊕ Fin s} (hr : Paired ρ) (a : Fin k) (b : Fin s) :
    (X (Sum.inl a) - X (Sum.inr b) : RPoly k s)^2 ∣ rename ρ f := by
  let S := preFiber ρ (Sum.inr b) ∪ preFiber ρ (Sum.inl a)
  have hn : Sum.inr b ≠ (Sum.inl a : Fin k ⊕ Fin s) := by simp
  have hc : S.card = 3 := by rw [preFiber_union_card _ _ _ hn,hr.single,hr.center]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact compact_two_factor _ _ _ hn f S o rfl ho (h3 S o hc ho)

theorem maximal_dvd {f : P n} (h : SymPeak f d)
    (h3 : Clusters f 3 2) (h4 : k ≤ 1 ∨ Clusters f 4 6)
    {ρ : Fin (n+1) → Fin (n+1)} (hv : validPairing ρ)
    (hk : pairCount ρ = k) (hs : singleCount ρ = s)
    (hm : ∀ τ, validPairing τ → rename τ f ≠ 0 → pairCount τ ≤ pairCount ρ) :
    Eq14GroupedFactor k s ∣ rename (compactMap ρ hv k s hk hs) f := by
  have hp := compact_paired ρ hv hk hs
  refine compact_Eq14_product _ ?_ (triple_mixed h3 hp)
    (compact_max_singleton_zero ρ hv k s hk hs f hm)
    (compact_singleton_sym ρ hv k s hk hs f h.sym)
  intro e
  have lt := e.prop
  cases h4 with
  | inl hl => omega
  | inr hc =>
    let g := compactMap ρ hv k s hk hs
    let S := preFiber g (Sum.inl e.val.1) ∪ preFiber g (Sum.inl e.val.2)
    have hn : Sum.inl e.val.1 ≠ (Sum.inl e.val.2 : Fin k ⊕ Fin s) :=
      fun he => (Nat.ne_of_lt lt) (congrArg Fin.val (Sum.inl.inj he))
    have he : S.card = 4 := by rw [preFiber_union_card _ _ _ hn,hp.center,hp.center]
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact compact_two_factor _ _ _ hn f S o rfl ho (hc S o he ho)

end FQHEResearch.JainA06
