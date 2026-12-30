import FQHEResearch.ChargedB03ThreeZero
import FQHEResearch.ChargedB03Image

/-! Assembly of the upper bound from the two-center order-three
test. This test is stated separately from the physical six-body
projector, for use with local jet calculations. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02GroupingShiftBridge
open JainA02MaximalPairs JainA02CompactPairing JainA02FiveShiftFactors
open JainA05PairMap JainA05LocalKernel

variable {n p k h : ℕ}

noncomputable def gamma (p : ℕ) : ℝ := 2*(2*p+1)/(3*p+1)

theorem gamma_gt (p : ℕ) : 1 < gamma p := by
  rw [gamma,lt_div_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem Balanced.zero {γ : ℝ} {T : RPoly k (2*h+1)}
    (B : Balanced h γ T) (hk : 4 ≤ k+h) (hh : 1 ≤ h) : T = 0 := by
  rcases eq_or_lt_of_le hh with e|e
  · subst h
    exact B.three_zero (by omega)
  exact B.deep_zero e

/-- At a non-full restriction, require the raw third-order congruence
only after the maximal-pair factor in B.22 has been extracted. -/
def Contact (n p : ℕ) (f : P (2*n)) : Prop :=
  ∀ Q, f = Delta (2*n)^(p-1)*Q → ∀ k h : ℕ, n = k+h → 1 ≤ h →
    ∀ u : Fin (2*n+1) → Fin k ⊕ Fin (2*h+1), Paired u →
      ∀ T, rename u Q = Eq14GroupedFactor k (2*h+1)*T → Layer h T → Exchange (gamma p) T

theorem readout_ne (hn : 4 ≤ n) (hp : 1 ≤ p) (i : Fin n) {f : P (2*n)}
    (hf : f ∈ K (2*n) p) (hd : ∀ j, degreeOf j f ≤ flux n p)
    (hc : Contact n p f) (hne : f ≠ 0) : readout p i f ≠ 0 := by
  obtain ⟨Q,he,hQ,hb⟩ := divide hp hf hd
  have hneQ : Q ≠ 0 := fun hz => hne (by rw [he,hz,mul_zero])
  obtain ⟨ρ,hρ,hF,hm⟩ := maximal_pairing_exists Q hneQ
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin] at ht
  by_cases htop : pairCount ρ = n
  · have hs : singleCount ρ = 1 := by omega
    rw [ne_eq,(full_readout i he hQ hb).2,pairs_eq hQ (compact_paired ρ hρ htop hs)]
    exact compact_restriction_nonzero ρ hρ n 1 htop hs Q hF
  let k := pairCount ρ
  let h := n-k
  have hs : singleCount ρ = 2*h+1 := by unfold h k; omega
  have hk : n = k+h := by unfold h k; omega
  have hh : 1 ≤ h := by unfold h k; omega
  obtain ⟨T,hT,heT,L⟩ := maximal_layer (h:=h) (by omega) hQ hb hρ hF hm
    (show pairCount ρ = k from rfl) hs rfl
  have hx := hc Q he k h hk hh _ (compact_paired ρ hρ rfl hs) T heT L
  exact False.elim (hT (Balanced.zero ⟨L,gamma_gt p,hx⟩ (by omega) hh))

theorem dimension_le (hn : 4 ≤ n) (hp : 1 ≤ p) (V : Submodule ℂ (P (2*n)))
    (hV : V ≤ K (2*n) p) (hd : ∀ f ∈ V, ∀ j, degreeOf j f ≤ flux n p)
    (hc : ∀ f ∈ V, Contact n p f) : Module.finrank ℂ V ≤ 3*n := by
  let i : Fin n := ⟨0,by omega⟩
  let F := (readout p i).domRestrict V
  have hf (f : V) : F f ∈ topSpace i := by
    obtain ⟨Q,he,hQ,hb⟩ := divide hp (hV f.prop) (hd _ f.prop)
    exact (full_readout i he hQ hb).1
  have hi : Function.Injective (F.codRestrict (topSpace i) hf) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    apply Subtype.ext
    by_contra hne
    exact readout_ne hn hp i (hV x.prop) (hd _ x.prop) (hc _ x.prop) hne
      (congrArg Subtype.val hx)
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans (top_dimension i)

end FQHEResearch.SingleHole
