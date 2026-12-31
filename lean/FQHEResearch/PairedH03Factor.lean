import FQHEResearch.PairedH03Eighth
import FQHEResearch.JainA06PairDegree

/-! Maximal-pair factor for the strengthened (R.17) space. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02GroupingShiftBridge
open JainA02Eq14Factors JainA02Eq14Symmetry JainA02Eq15Product JainA02CompactEq14
open JainA02FiveShiftFactors JainA02FirstPairResidual JainA02MaximalPairs JainA02CompactPairing
open JainA05PairMap JainA05LocalKernel JainA06

variable {N k s : ℕ}

def strongFactor (k s : ℕ) : RPoly k s :=
  (∏ e : CenterEdge k,(X (Sum.inl e.val.2)-X (Sum.inl e.val.1))^8) *
  (∏ e : Fin k × Fin s,(X (Sum.inl e.1)-X (Sum.inr e.2))^2) *
  (∏ e : CenterEdge s,(X (Sum.inr e.val.2)-X (Sum.inr e.val.1))^2)

def strongPower : Edge14 k s → ℕ
  | .inl (.inl _) => 8
  | _ => 2

theorem strong_grade (k s : ℕ) :
    IsHomogeneous (strongFactor k s) (6*k.choose 2 + 2*(k+s).choose 2) := by
  have hc := diff_prod_grade (I:=PairVar k s)
    (fun e : CenterEdge k => Sum.inl e.val.2) (fun e => Sum.inl e.val.1) 8
  have hm := diff_prod_grade (I:=PairVar k s)
    (fun e : Fin k × Fin s => Sum.inl e.1) (fun e => Sum.inr e.2) 2
  have hs := diff_prod_grade (I:=PairVar k s)
    (fun e : CenterEdge s => Sum.inr e.val.2) (fun e => Sum.inr e.val.1) 2
  have he : 6*k.choose 2 + 2*(k+s).choose 2 =
      k.choose 2*8 + k*s*2 + s.choose 2*2 := by
    have h := choose_two (k+s)
    push_cast at h
    zify
    linarith [choose_two k,choose_two s]
  rw [he]
  simpa only [center_card,Fintype.card_prod,Fintype.card_fin] using (hc.mul hm).mul hs

theorem strong_sep (k s : ℕ) : separate (strongFactor k s) := by
  let z : RPoly k s := ∏ e : CenterEdge k,(X (Sum.inl e.val.2)-X (Sum.inl e.val.1))^2
  have he : strongFactor k s = z * Eq14GroupedFactor k s := by
    unfold strongFactor z Eq14GroupedFactor
    rw [← mul_assoc,← mul_assoc,← prod_mul_distrib]
    simp only [← pow_add]
  rw [he]
  constructor
  · intro σ
    rw [map_mul,Eq14_center_sym]
    congr 1
    unfold z
    simp only [map_prod,map_pow,map_sub,rename_X,Sum.map_inl]
    exact even_pair_product_permute Sum.inl σ 1
  · intro σ
    rw [map_mul,Eq14_singleton_sym]
    simp [z]

theorem strong_dvd {p : P N} (hp : Residual p) (he : Eighth p)
    (ρ : Fin (N+1) → Fin (N+1)) (hv : validPairing ρ) (hk : pairCount ρ = k)
    (hs : singleCount ρ = s)
    (hm : ∀ τ, validPairing τ → rename τ p ≠ 0 → pairCount τ ≤ pairCount ρ) :
    strongFactor k s ∣ rename (compactMap ρ hv k s hk hs) p := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  letI : IsDomain (RPoly k s) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have h : (∏ e : Edge14 k s,difference14 e ^ strongPower e) = strongFactor k s := by
    unfold strongFactor
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp [difference14,strongPower,endpoints14,endpoints]
  have hf := compact_paired ρ hv hk hs
  rw [← h]
  apply variable_prime_powers
  · exact fun e _ => generic_diff_prime _ _ (endpoints14_ne e)
  · intro e _ f _ hne
    apply generic_distinct_not_dvd _ _ _ _ (endpoints14_ne e) (endpoints14_ne f)
    · rintro ⟨h₁,h₂⟩
      exact hne (endpoints14_injective (Prod.ext h₁ h₂))
    · exact endpoints14_reverse_ne e f
  · rintro ((e|e)|e) _
    · exact he _ hf _ _ (fun h => (Nat.ne_of_lt e.prop) (congrArg Fin.val h))
    · exact mixed_factor hf hp e.1 e.2
    · have hn : e.val.1 ≠ e.val.2 := fun h => (Nat.ne_of_lt e.prop) (congrArg Fin.val h)
      exact generic_singleton_square _ _ (fun h => hn (Sum.inr.inj h)) _
        (compact_max_singleton_zero ρ hv k s hk hs p hm _ _ hn)
        (compact_singleton_sym ρ hv k s hk hs p hp.sym _ _)

end FQHEResearch.PairedH03
