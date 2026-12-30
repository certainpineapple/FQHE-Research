import FQHEResearch.ChargedB04OddBound

/-! Paper II, B.17 and B.22. Maximal-pair quotients at the odd
single-hole flux. The six-body penalty has not yet been imposed. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02PhysicalDelta JainA05LocalKernel JainA05PairMap JainA05PairResidual JainA02RelativeIdeal
open JainA02MaximalPairs JainA02CompactPairing JainA02Eq15MixedFactor
open JainA02Eq14Symmetry JainA02CompactEq14Degree JainA02Eq15Degree
open JainA02GroupingShiftBridge JainA02FiveShiftFactors JainA02RestrictionOrbit

def flux (n p : ℕ) := (2*p+1)*n-1

variable {n k h p s : ℕ}

structure Layer (h : ℕ) (T : RPoly k s) : Prop where
  count : s = 2*h+1
  center : ∀ i, degreeOf (Sum.inl i) T ≤ 2*h+2
  single : ∀ t, degreeOf (Sum.inr t) T + h + 1 ≤ k
  sym : ∀ σ : Equiv.Perm (Fin k), rename (Sum.map σ id) T = T
  symZ : ∀ σ : Equiv.Perm (Fin s), rename (Sum.map id σ) T = T
  five : ∀ i j : Fin k, i ≠ j → ∀ t : Fin s, rename (collapseCenterPair i j t) T = 0

theorem divide {f : P (2*n)} (hp : 1 ≤ p) (hf : f ∈ K (2*n) p)
    (hd : ∀ i, degreeOf i f ≤ flux n p) :
    ∃ Q, f = Delta (2*n)^(p-1)*Q ∧ Residual Q ∧ ∀ i, degreeOf i Q ≤ 3*n-1 := by
  obtain ⟨Q,he,hQ⟩ := K_division hp hf
  refine ⟨Q,he,hQ,fun i => ?_⟩
  by_cases hz : Q = 0
  · simp [hz]
  have hb := hd i
  have hm : (2*p+1)*n = (p-1)*(2*n) + 3*n := by
    calc
      _ = (2*(p-1+1)+1)*n := by rw [Nat.sub_add_cancel hp]
      _ = _ := by ring
  rw [quotient_degree he hz,flux,hm] at hb
  omega

theorem pair_symZ {Q : P (2*n)} (hQ : Residual Q)
    {f : Fin (2*n+1) → Fin k ⊕ Fin s} (hf : Paired f) (σ : Equiv.Perm (Fin s)) :
    rename (Sum.map id σ) (rename f Q) = rename f Q := by
  rw [rename_rename]
  apply symmetric_restriction_eq Q hQ.sym
  intro j
  let e := Equiv.sumCongr (Equiv.refl (Fin k)) σ
  let E : {i // (Sum.map id σ ∘ f) i = j} ≃ {i // f i = e.symm j} :=
    Equiv.subtypeEquivRight (fun i => e.apply_eq_iff_eq_symm_apply)
  rw [Fintype.card_congr E]
  cases j with
  | inl i => rfl
  | inr t =>
    change Fintype.card {i // f i = Sum.inr (σ.symm t)} = _
    simp only [Fintype.card_subtype]
    exact (hf.single _).trans (hf.single _).symm

theorem maximal_layer (hn₁ : 1 ≤ n) {Q : P (2*n)} (hQ : Residual Q) (hd : ∀ i, degreeOf i Q ≤ 3*n-1)
    {ρ : Fin (2*n+1) → Fin (2*n+1)} (hρ : validPairing ρ) (hn : rename ρ Q ≠ 0)
    (hm : ∀ τ, validPairing τ → rename τ Q ≠ 0 → pairCount τ ≤ pairCount ρ)
    (hk : pairCount ρ = k) (hs : singleCount ρ = s) (hc : s = 2*h+1) :
    ∃ T : RPoly k s, T ≠ 0 ∧
      rename (compactMap ρ hρ k s hk hs) Q = Eq14GroupedFactor k s * T ∧ Layer h T := by
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin] at ht
  have hf := compact_paired ρ hρ hk hs
  obtain ⟨hw,hz⟩ := paired_degree hf hd
  obtain ⟨hF,T,hT,he,hsym,hfive⟩ := maximal_factorization ρ hρ hk hs hQ hn hm
  have hG : Eq14GroupedFactor k s ≠ 0 := fun hz => hF (by rw [he,hz,zero_mul])
  refine ⟨T,hT,he,hc,?_,?_,hsym,?_,hfive⟩
  · intro i
    have hi := i.isLt
    have hb := hw i
    rw [he,generic_degree_mul _ _ _ hG hT,Eq14_center_exact_degree] at hb
    omega
  · intro t
    have hb := hz t
    rw [he,generic_degree_mul _ _ _ hG hT,Eq14_singleton_exact_degree] at hb
    omega
  · intro σ
    have heq := pair_symZ hQ hf σ
    rw [he,map_mul,Eq14_singleton_sym] at heq
    exact mul_left_cancel₀ hG heq

end FQHEResearch.SingleHole
