import FQHEResearch.ChargedB06GroupDegree

/-! Minimum degree of a nonzero symmetric residual with at most eight
variables. This argument uses no global flux or singlet hypothesis. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06.Radial
open JainA02RelativeIdeal JainA02GroupingShiftBridge JainA02Eq15Product
open JainA02FiveShiftFactors JainA02MaximalGrouping JainA02MaximalPairs
open JainA02Eq15MixedFactor JainA05LocalKernel JainA05PairResidual
open JainA02CompactPairing

variable {n k s : ℕ}

private theorem remaining (T : RPoly k s) (hT : T ≠ 0)
    (hsym : ∀ σ : Equiv.Perm (Fin k), rename (Sum.map σ id) T = T)
    (hfive : ∀ i j : Fin k, i ≠ j → ∀ t : Fin s,
      rename (collapseCenterPair i j t) T = 0) (hk : 2*k+s ≤ 8) :
    lower (2*k+s) ≤ first k s + height T := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  obtain ⟨g,hG,hmax⟩ := maximal_grouping_exists T hT
  obtain ⟨Q,hQ⟩ := Eq15_product_dvd T hsym hfive g hmax
  have hnQ : Q ≠ 0 := fun he => hG (by rw [hQ,he,mul_zero])
  have hnF : Eq15Factor (s:=s) g ≠ 0 := fun he => hG (by rw [hQ,he,zero_mul])
  have hb : height (restriction g T) ≤ height T := height_rename _ _
  rw [hQ, height_mul hnF hnQ, height_second g hnF] at hb
  exact (degree_floor g hk).trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hb) _)

theorem small_degree (hn : n+1 ≤ 8) (Q : P n) (hQ : Residual Q) (hne : Q ≠ 0) :
    lower (n+1) ≤ height Q := by
  classical
  obtain ⟨ρ,hρ,hF,hmax⟩ := maximal_pairing_exists Q hne
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin] at ht
  let k := pairCount ρ
  let s := singleCount ρ
  have he : n+1 = 2*k+s := by unfold k s; omega
  obtain ⟨hG,T,hT,hp,hsym,hfive⟩ := maximal_factorization ρ hρ
    (show pairCount ρ = k from rfl) (show singleCount ρ = s from rfl) hQ hF hmax
  have hnF : Eq14GroupedFactor k s ≠ 0 := fun hz => hG (by rw [hp,hz,zero_mul])
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  have hh := height_rename (compactMap ρ hρ k s rfl rfl) Q
  rw [hp, height_mul hnF hT, height_first hnF] at hh
  rw [congrArg lower he]
  exact (remaining T hT hsym hfive (by omega)).trans hh

end FQHEResearch.ChargedB06.Radial
