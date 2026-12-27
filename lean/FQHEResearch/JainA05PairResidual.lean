import FQHEResearch.JainA05PairMap

/-! Paper I, §10. Remove the pair factors for a general number of
singletons. The five-particle test at three image variables contributes
one further zero after removal of the ten forced powers. -/

open MvPolynomial
namespace FQHEResearch.JainA05PairResidual
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA05PairMap
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FirstPairPhysical
open FQHEResearch.JainA02FirstPairResidual
open FQHEResearch.JainA02CompactPairing
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02Eq15MixedFactor
open FQHEResearch.JainA02FiveResidualActual
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02CompactEq14
open FQHEResearch.JainA02Eq14Symmetry
open FQHEResearch.JainA02CollapseDegree

variable {q k s : ℕ} {f : Fin (q+1) → Fin k ⊕ Fin s} {Q : P q}

theorem paired_dvd (hf : Paired f) (hQ : Residual Q)
    (hmax : ∀ a b : Fin s, a ≠ b →
      rename (collapseAny (Sum.inr a) (Sum.inr b)) (rename f Q) = 0)
    (hsym : ∀ a b : Fin s, rename (Equiv.swap (Sum.inr a) (Sum.inr b))
      (rename f Q) = rename f Q) : Eq14GroupedFactor k s ∣ rename f Q :=
  compact_Eq14_product _ (fun e => center_factor hf hQ _ _
    (fun he => (Nat.ne_of_lt e.prop) (congrArg Fin.val he))) (mixed_factor hf hQ) hmax hsym

theorem residual_vanishes (hf : Paired f) (hQ : Residual Q) {T : RPoly k s}
    (hT : rename f Q = Eq14GroupedFactor k s*T) (a b : Fin k) (hne : a ≠ b) (t : Fin s) :
    rename (collapseCenterPair a b t) T = 0 := by
  rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hab | hba
  · exact residual_five_zero a b t hab _ _ hT (five_order hf hQ _ _ _ hne)
  · have he : collapseCenterPair a b t = collapseCenterPair b a t := by
      funext i
      cases i <;> simp [collapseCenterPair,or_comm]
    rw [he]
    exact residual_five_zero b a t hba _ _ hT (five_order hf hQ _ _ _ hne.symm)

theorem paired_degree (hf : Paired f) {d : ℕ} (hd : ∀ i, degreeOf i Q ≤ d) :
    (∀ i, degreeOf (Sum.inl i) (rename f Q) ≤ 2*d) ∧
    (∀ t, degreeOf (Sum.inr t) (rename f Q) ≤ d) := by
  have hb (x : Fin k ⊕ Fin s) : degreeOf x (rename f Q) ≤ (preFiber f x).card * d := by
    apply (collapse_degree_bound f Q (fun _ => d) hd x).trans
    simp only [Finset.sum_const,smul_eq_mul,Nat.cast_id,preFiber,le_refl]
  constructor
  · intro i
    simpa only [hf.center] using hb (Sum.inl i)
  · intro t
    simpa only [hf.single,one_mul] using hb (Sum.inr t)

theorem maximal_factorization (ρ : Fin (q+1) → Fin (q+1)) (hρ : validPairing ρ)
    (hk : pairCount ρ = k) (hs : singleCount ρ = s)
    (hQ : Residual Q) (hn : rename ρ Q ≠ 0)
    (hm : ∀ τ, validPairing τ → rename τ Q ≠ 0 → pairCount τ ≤ pairCount ρ) :
    let F := rename (compactMap ρ hρ k s hk hs) Q
    F ≠ 0 ∧ ∃ T : RPoly k s, T ≠ 0 ∧ F = Eq14GroupedFactor k s*T ∧
      (∀ σ : Equiv.Perm (Fin k), rename (Sum.map σ id) T = T) ∧
      ∀ i j : Fin k, i ≠ j → ∀ t : Fin s, rename (collapseCenterPair i j t) T = 0 := by
  have hf := compact_paired ρ hρ hk hs
  have hF := compact_restriction_nonzero ρ hρ k s hk hs Q hn
  obtain ⟨T,hT⟩ := paired_dvd hf hQ (compact_max_singleton_zero ρ hρ k s hk hs Q hm)
    (compact_singleton_sym ρ hρ k s hk hs Q hQ.sym)
  exact ⟨hF,T,fun hz => hF (by rw [hT,hz,mul_zero]),hT,
    Eq14_residual_center_sym _ _ hF hT (compact_center_symmetric ρ hρ k s hk hs Q hQ.sym),
    residual_vanishes hf hQ hT⟩

end FQHEResearch.JainA05PairResidual
