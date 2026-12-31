import FQHEResearch.ChargedF03Kernel
import FQHEResearch.JainA05PairResidual

/-! F.6 at the actual flux. The bound on a singleton is written without
truncated subtraction. It remains informative when d = a − s − 2 is
negative, and in particular excludes the unpaired stratum. -/

open MvPolynomial
namespace FQHEResearch.ManyHoles
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02GroupingShiftBridge
open JainA02MaximalPairs JainA02CompactPairing JainA02FiveShiftFactors
open JainA02Eq15MixedFactor JainA02Eq14Symmetry JainA02CompactEq14Degree
open JainA02Eq15Degree JainA02RestrictionOrbit
open JainA05LocalKernel JainA05PairMap JainA05PairResidual

variable {s h p k a b : ℕ}

structure Layer (s h : ℕ) (T : RPoly a b) : Prop where
  size : 2*a+b = N s h
  positive : 1 ≤ a
  center : ∀ i, degreeOf (Sum.inl i) T ≤ h+b
  single : ∀ t, degreeOf (Sum.inr t) T + s+3 ≤ 2*a
  sym : ∀ σ : Equiv.Perm (Fin a), rename (Sum.map σ id) T = T
  symY : ∀ σ : Equiv.Perm (Fin b), rename (Sum.map id σ) T = T
  five : ∀ i j : Fin a, i ≠ j → ∀ t : Fin b, rename (collapseCenterPair i j t) T = 0

theorem divide {f : P (q s h)} (hp : 1 ≤ p) (hf : f ∈ Z s h p) :
    ∃ Q, f = Delta (q s h)^(p-1)*Q ∧ Residual Q ∧
      ∀ i, degreeOf i Q ≤ q s h + mu s h := by
  obtain ⟨hK,hM,_⟩ := zeroMode_iff.mp hf
  obtain ⟨Q,he,hQ⟩ := K_division hp hK
  refine ⟨Q,he,hQ,fun i => ?_⟩
  by_cases hz : Q = 0
  · simp [hz]
  have hb := hM i
  have hm : p * q s h = (p-1)*q s h + q s h := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  rw [quotient_degree he hz,flux,hm] at hb
  omega

theorem symY_restriction {Q : P k} (hQ : Residual Q)
    {f : Fin (k+1) → Fin a ⊕ Fin b} (hf : Paired f) (σ : Equiv.Perm (Fin b)) :
    rename (Sum.map id σ) (rename f Q) = rename f Q := by
  rw [rename_rename]
  apply symmetric_restriction_eq Q hQ.sym
  intro j
  let e := Equiv.sumCongr (Equiv.refl (Fin a)) σ
  let E : {i // (Sum.map id σ ∘ f) i = j} ≃ {i // f i = e.symm j} :=
    Equiv.subtypeEquivRight (fun _ => e.apply_eq_iff_eq_symm_apply)
  rw [Fintype.card_congr E]
  cases j with
  | inl i => rfl
  | inr t =>
    change Fintype.card {i // f i = Sum.inr (σ.symm t)} = _
    simp only [Fintype.card_subtype]
    exact (hf.single _).trans (hf.single _).symm

theorem maximal_layer {Q : P (q s h)} (hQ : Residual Q)
    (hd : ∀ i, degreeOf i Q ≤ q s h + mu s h)
    {ρ : Fin (N s h) → Fin (N s h)} (hρ : validPairing ρ) (hn : rename ρ Q ≠ 0)
    (hm : ∀ τ, validPairing τ → rename τ Q ≠ 0 → pairCount τ ≤ pairCount ρ)
    (ha : pairCount ρ = a) (hb : singleCount ρ = b) :
    ∃ T : RPoly a b, T ≠ 0 ∧
      rename (compactMap ρ hρ a b ha hb) Q = Eq14GroupedFactor a b * T ∧ Layer s h T := by
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin,ha,hb,particles] at ht
  have hf := compact_paired ρ hρ ha hb
  obtain ⟨hw,hy⟩ := paired_degree hf hd
  obtain ⟨hF,T,hT,he,hsym,hfive⟩ := maximal_factorization ρ hρ ha hb hQ hn hm
  have hG : Eq14GroupedFactor a b ≠ 0 := fun hz => hF (by rw [he,hz,zero_mul])
  have hs (t : Fin b) : degreeOf (Sum.inr t) T + s+3 ≤ 2*a := by
    have := t.isLt
    have hd' := hy t
    rw [he,generic_degree_mul _ _ _ hG hT,Eq14_singleton_exact_degree,q,mu] at hd'
    omega
  refine ⟨T,hT,he,by rw [particles]; omega,?_,?_,hs,hsym,?_,hfive⟩
  · by_contra! hz
    have := hs ⟨0,by omega⟩
    omega
  · intro i
    have hi := i.isLt
    have hd' := hw i
    rw [he,generic_degree_mul _ _ _ hG hT,Eq14_center_exact_degree,q,mu] at hd'
    omega
  · intro σ
    have heq := symY_restriction hQ hf σ
    rw [he,map_mul,Eq14_singleton_sym] at heq
    exact mul_left_cancel₀ hG heq

end FQHEResearch.ManyHoles
