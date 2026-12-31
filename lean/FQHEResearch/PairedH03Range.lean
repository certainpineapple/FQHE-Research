import FQHEResearch.PairedH03Top
import FQHEResearch.PairedH03PairedLower

/-! Upper rank at the last nonempty pair layer. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02GroupingShiftBridge
open JainA02MaximalPairs JainA02CompactPairing JainA02CanonicalPairs

variable {N R j : ℕ} {V : Submodule ℂ (P N)}

structure PurePair (N j : ℕ) (p : P N) : Prop where
  mem : p ∈ disk N (blockDegree (N+1) j) critical
  eighth : Eighth p

theorem top_exists {p : P N} (h : p ≠ 0) : ∃ ρ, TopPair p ρ := by
  obtain ⟨ρ,hv,hn,hm⟩ := maximal_pairing_exists p h
  exact ⟨ρ,hv,hn,hm⟩

theorem pure_finite (h : ∀ p ∈ V, PurePair N j p) : Module.Finite ℂ V := by
  letI := finite_disk N (blockDegree (N+1) j) critical
  have hv : V ≤ disk N (blockDegree (N+1) j) critical := fun p hp => (h p hp).mem
  exact Module.Finite.of_injective (Submodule.inclusion hv) (Submodule.inclusion_injective hv)

def compactRead (V : Submodule ℂ (P N)) (ρ : Fin (N+1) → Fin (N+1)) (hv : validPairing ρ) :=
  (rename (R:=ℂ) (compactMap ρ hv _ _ rfl rfl)).toLinearMap.comp V.subtype

theorem read_zero (V : Submodule ℂ (P N)) (ρ : Fin (N+1) → Fin (N+1)) (hv : validPairing ρ)
    (x : V) (h : rename ρ x.val = 0) : compactRead V ρ hv x = 0 := by
  apply rename_injective _ (compactEmbedding ρ hv _ _ rfl rfl).injective
  change rename _ (rename _ x.val) = _
  rw [rename_rename,compact_factor,h,map_zero]

theorem pure_rank (hm : Large (N+1) R) (hj : j ≤ R) (h : ∀ p ∈ V, PurePair N j p)
    {ρ : Fin (N+1) → Fin (N+1)} (hv : validPairing ρ)
    (hd : charge ρ ∈ charges true (N+1) j)
    (hb : ∀ p ∈ V, ∀ τ, TopPair p τ → charge τ ≤ charge ρ) :
    Module.finrank ℂ (LinearMap.range (compactRead V ρ hv)) ≤ sector (charge ρ) j := by
  let k := pairCount ρ
  let s := singleCount ρ
  let B := pairSpace k s (j-neutral (charge ρ))
  let L := leftMul (strongFactor k s)
  letI : Module.Finite ℂ B := (pair_dimension _ _ _).1
  have hsub : LinearMap.range (compactRead V ρ hv) ≤ B.map L := by
    rintro _ ⟨x,rfl⟩
    by_cases hn : rename ρ x.val = 0
    · rw [read_zero V ρ hv x hn]; exact Submodule.zero_mem _
    have hx : x.val ≠ 0 := fun he => hn (by rw [he,map_zero])
    obtain ⟨τ,ht⟩ := top_exists hx
    have hu := hb _ x.prop τ ht
    unfold charge at hu
    have ht' : TopPair x.val ρ :=
      ⟨hv,hn,fun g hg hgn => le_trans (ht.largest g hg hgn) (by omega)⟩
    obtain ⟨hp,he⟩ := h _ x.prop
    obtain ⟨_,q,hq,eq⟩ := top_quotient ht' hp.2.1 he hm hp.1 rfl rfl
    refine ⟨q,hq,?_⟩
    rw [show L q = strongFactor k s*q from leftMul_apply _ _]
    exact eq.symm
  have hc := pairing_count_total ρ hv
  rw [Fintype.card_fin] at hc
  have ha := allowed hm hj hd
  have hd' := ha.label
  unfold charge at hd' ⊢
  have hk : k = smallGroup (N+1) (charge ρ) := by unfold k charge; omega
  have hs : s = freeSites (N+1) (charge ρ) := by unfold s freeSites; unfold k at hk; omega
  have he : Module.finrank ℂ B = sector (charge ρ) j := by
    unfold B
    rw [hk,hs,ha.dimension]
  exact (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le _ _).trans he.le)

end FQHEResearch.PairedH03
