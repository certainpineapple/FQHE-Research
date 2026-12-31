import FQHEResearch.PairedH03Factor
import FQHEResearch.PairedH03Sector

/-! Graded remainders on a maximal pairing of an eighth-power state. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02GroupingShiftBridge
open JainA02MaximalPairs JainA02CompactPairing JainA05PairMap JainA05LocalKernel
open JainA02FirstPairPhysical JainA02RestrictionOrbit JainA06

variable {N k s j R : ℕ} {p : P N} {ρ : Fin (N+1) → Fin (N+1)}

structure TopPair (p : P N) (ρ : Fin (N+1) → Fin (N+1)) : Prop where
  valid : validPairing ρ
  active : rename ρ p ≠ 0
  largest : ∀ τ, validPairing τ → rename τ p ≠ 0 → pairCount τ ≤ pairCount ρ

def charge (ρ : Fin (N+1) → Fin (N+1)) : ℤ := 4*(pairCount ρ:ℤ) - (N+1:ℕ)

theorem secondary_sym {f : Fin (N+1) → PairVar k s} (hp : Residual p)
    (hf : Paired f) (σ : Equiv.Perm (Fin s)) :
    rename (Sum.map id σ) (rename f p) = rename f p := by
  rw [rename_rename]
  apply symmetric_restriction_eq _ hp.sym
  intro j
  let e := Equiv.sumCongr (Equiv.refl (Fin k)) σ
  let E : {i // (Sum.map id σ ∘ f) i = j} ≃ {i // f i = e.symm j} :=
    Equiv.subtypeEquivRight fun _ => e.apply_eq_iff_eq_symm_apply
  rw [Fintype.card_congr E]
  cases j with
  | inl _ => rfl
  | inr t =>
    change Fintype.card {i // f i = Sum.inr (σ.symm t)} = _
    simp only [Fintype.card_subtype]
    exact (hf.single _).trans (hf.single _).symm

theorem block_int (hm : Large (N+1) R) (j : ℕ) :
    (blockDegree (N+1) j : ℤ) = degree (N+1) + j := by
  have hn : 2 ≤ ((N+1:ℕ):ℤ) := by unfold Large at hm; omega
  have h := degree_four (N+1)
  have he := mul_nonneg (show 0 ≤ 3*((N+1:ℕ):ℤ) by omega)
    (show 0 ≤ ((N+1:ℕ):ℤ)-2 by omega)
  unfold blockDegree
  omega

theorem top_quotient (ht : TopPair p ρ) (hp : Residual p) (he : Eighth p)
    (hm : Large (N+1) R) (hd : IsHomogeneous p (blockDegree (N+1) j))
    (hk : pairCount ρ = k) (hs : singleCount ρ = s) :
    charge ρ ∈ charges true (N+1) j ∧
    ∃ q ∈ pairSpace k s (j-neutral (charge ρ)),
      rename (compactMap ρ ht.valid k s hk hs) p = strongFactor k s * q := by
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  let f := compactMap ρ ht.valid k s hk hs
  obtain ⟨q,hq⟩ := strong_dvd hp he ρ ht.valid hk hs ht.largest
  have hn := compact_restriction_nonzero ρ ht.valid k s hk hs p ht.active
  have hg := hd.rename_isHomogeneous (f:=f)
  unfold f at hg
  rw [hq] at hn hg
  obtain ⟨d,hD,hqd⟩ := homogeneous_division hg hn (strong_grade k s)
  have hc := pairing_count_total ρ ht.valid
  rw [Fintype.card_fin,hk,hs] at hc
  have hb := paired_degree (show k+(k+s) = N+1 by omega)
  rw [← hk] at hb
  have hu : neutral (charge ρ) + d = j := by
    have := block_int hm j
    unfold charge
    rw [← hk] at hD
    omega
  refine ⟨mem_charges.mpr ⟨?_,by omega⟩, q,⟨by rwa [show j-neutral (charge ρ) = d by omega],?_⟩,hq⟩
  · change (charge ρ + ↑(N+1:ℕ))%4 = 0
    unfold charge
    omega
  · have hne : strongFactor k s ≠ 0 := fun h => hn (by rw [h,zero_mul])
    constructor
    · intro σ
      have h := compact_center_symmetric ρ ht.valid k s hk hs p hp.sym σ
      rw [hq,map_mul,(strong_sep k s).1] at h
      exact mul_left_cancel₀ hne h
    · intro σ
      have h := secondary_sym hp (compact_paired ρ ht.valid hk hs) σ
      rw [hq,map_mul,(strong_sep k s).2] at h
      exact mul_left_cancel₀ hne h

end FQHEResearch.PairedH03
