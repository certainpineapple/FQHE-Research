import FQHEResearch.JainA05LocalKernel

/-! Paper I, §10 and B04. Relative orders after merging
arbitrary disjoint pairs. This version has no restriction on the number
of unpaired particles and uses no coordinate degree bound. -/

open MvPolynomial
namespace FQHEResearch.JainA05PairMap
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FirstPairPhysical
open FQHEResearch.JainA02CompactPairing
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02FiveResidualActual
open FQHEResearch.JainA02FiveShiftFactors

variable {q k s : ℕ} {f : Fin (q+1) → Fin k ⊕ Fin s} {Q : P q}

structure Paired (f : Fin (q+1) → Fin k ⊕ Fin s) : Prop where
  center : ∀ a, (preFiber f (Sum.inl a)).card = 2
  single : ∀ t, (preFiber f (Sum.inr t)).card = 1

theorem compact_paired (ρ : Fin (q+1) → Fin (q+1)) (hρ : validPairing ρ)
    (hk : pairCount ρ = k) (hs : singleCount ρ = s) :
    Paired (compactMap ρ hρ k s hk hs) := by
  constructor
  · intro a
    unfold preFiber
    rw [compact_fiber,← pairSize,compact_center_size]
  · intro t
    unfold preFiber
    rw [compact_fiber,← pairSize,compact_single_size]

theorem center_factor (hf : Paired f) (hQ : Residual Q) (a b : Fin k) (hne : a ≠ b) :
    (X (Sum.inl b) - X (Sum.inl a) : RPoly k s)^6 ∣ rename f Q := by
  let S := preFiber f (Sum.inl a) ∪ preFiber f (Sum.inl b)
  have ht : Sum.inl a ≠ (Sum.inl b : Fin k ⊕ Fin s) := fun h => hne (Sum.inl.inj h)
  have hc : S.card = 4 := by rw [preFiber_union_card _ _ _ ht,hf.center,hf.center]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact compact_two_factor _ _ _ ht Q S o rfl ho (hQ.cluster4 S o hc ho)

theorem mixed_factor (hf : Paired f) (hQ : Residual Q) (a : Fin k) (t : Fin s) :
    (X (Sum.inl a) - X (Sum.inr t) : RPoly k s)^2 ∣ rename f Q := by
  let S := preFiber f (Sum.inr t) ∪ preFiber f (Sum.inl a)
  have ht : Sum.inr t ≠ (Sum.inl a : Fin k ⊕ Fin s) := by simp
  have hc : S.card = 3 := by rw [preFiber_union_card _ _ _ ht,hf.single,hf.center]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact compact_two_factor _ _ _ ht Q S o rfl ho (hQ.cluster3 S o hc ho)

theorem five_order (hf : Paired f) (hQ : Residual Q) (a b : Fin k) (t : Fin s)
    (hne : a ≠ b) : (Polynomial.X : Polynomial (RPoly k s))^11 ∣
      fiveShift a b t (rename f Q) := by
  let A := preFiber f (Sum.inl a)
  let B := preFiber f (Sum.inl b)
  let D := preFiber f (Sum.inr t)
  let S := A ∪ B ∪ D
  have h₁ : Disjoint A B := preFiber_disjoint f _ _ (by simp [hne])
  have h₂ : Disjoint (A ∪ B) D := Finset.disjoint_union_left.mpr
    ⟨preFiber_disjoint f _ _ (by simp),preFiber_disjoint f _ _ (by simp)⟩
  have hc : S.card = 5 := by
    unfold S A B D
    rw [Finset.card_union_of_disjoint h₂,Finset.card_union_of_disjoint h₁,
      hf.center,hf.center,hf.single]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have ht (i) (hi : i ∈ S) : insideTriple a b t (f i) := by
    simpa [S,A,B,D,preFiber,insideTriple,or_assoc] using hi
  exact five_relative_shift_dvd f S o a b t (ht o ho) ht Q (hQ.cluster5 S o hc ho)

end FQHEResearch.JainA05PairMap
