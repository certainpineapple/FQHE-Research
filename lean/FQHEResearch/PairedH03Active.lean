import FQHEResearch.PairedH03Detector
import FQHEResearch.JainA05PairResidual

/-! A maximal restriction of a nonzero disk state supplies a nonzero
coordinate in a layer of the correct grade. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02CompactPairing JainA02MaximalPairs JainA05LocalKernel JainA05PairMap

variable {N k s j R χ : ℕ} {p : P N} {q : Shape} {t : ℂ}

open JainA02Eq14Symmetry JainA05PairResidual JainA06

def Detected (p : P N) (q : Shape) (χ j : ℕ) :=
  Nonempty (Reading N q) ∧ ∀ e : Reading N q, extract e χ p ∈ target q χ j ∧ extract e χ p ≠ 0

theorem from_marking (hp : p ∈ disk N (blockDegree (N+1) j) t)
    (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0)
    {f : Fin (N+1) → PairVar k s} (hf : Paired f) (hs : 2*k+s = N+1)
    {T : RPoly k s} (hn : rename f p ≠ 0) (he : rename f p = Eq14GroupedFactor k s * T)
    (hT : Reduced T) {u : Fin k → Labels q} {a : Fin s → Labels q}
    (L : Layout q u a) (H : Best u a T) :
    q ∈ layers (penalty t) (N+1) j ∧ Detected p q (penalty t) j := by
  obtain ⟨hk,hs'⟩ := L.sizes
  subst k s
  have hsize := q.size_eq.trans hs
  have hgrade := hp.1.rename_isHomogeneous (f:=f)
  have hn' := hn
  rw [he] at hgrade hn'
  letI := poly_domain (PairVar q.pairs q.singles)
  obtain ⟨d,hd,hD⟩ := homogeneous_division hgrade hn' (pair_grade _ _)
  have hM := disk_law hp.2.2.2 hf he hT
  obtain ⟨F,hF⟩ := H.factor L hM ht
  have ha := H.active
  have hgf : IsHomogeneous (markValue u a T) d := hD.rename_isHomogeneous
  rw [hF] at ha hgf
  letI := poly_domain (Labels q)
  obtain ⟨r,hr,hg⟩ := homogeneous_division hgf ha (extra_grade _ _)
  have hjr : q.shift (penalty t) + r = j := by
    have hb := block_int hm j
    have hc := gap_balance q (penalty t)
    rw [hsize] at hc
    omega
  let e : Reading N q := ⟨f,hf,u,a,L⟩
  refine ⟨mem_layers.mpr ⟨hsize,by omega⟩,⟨e⟩,fun b => ?_⟩
  rw [extract_eq b e hp.2.1 hT he hn hF H.active]
  constructor
  · have hsep : q.b = 0 ∨ q.A = 0 := by
      rcases Shape.remaining (χ:=penalty t) hm hsize (by omega) with h|h
      · exact .inl h.1
      exact .inr h.2.1
    refine ⟨?_,four_triple hsep (quotient_sym L H hT hF)⟩
    rw [show j-q.shift (penalty t) = r by omega]
    exact hg.rename_isHomogeneous
  intro h0
  have hz := rename_injective (R:=ℂ) _ (combine q).injective (h0.trans (map_zero _).symm)
  exact ha (by rw [hz,mul_zero])

theorem active_layer (hp : p ∈ disk N (blockDegree (N+1) j) t) (hn : p ≠ 0)
    (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    ∃ q ∈ layers (penalty t) (N+1) j, Detected p q (penalty t) j := by
  obtain ⟨ρ,hρ⟩ := top_exists hn
  obtain ⟨hP,T,hT,he,hc,h5⟩ := maximal_factorization ρ hρ.valid rfl rfl hp.2.1
    hρ.active hρ.largest
  have hf := compact_paired ρ hρ.valid rfl rfl
  have hL : Reduced T := by
    refine ⟨hc,?_,h5⟩
    intro σ
    have h := secondary_sym hp.2.1 hf σ
    rw [he,map_mul,Eq14_singleton_sym] at h
    letI := poly_domain (PairVar (pairCount ρ) (singleCount ρ))
    exact mul_left_cancel₀ (fun hz => hP (by rw [he,hz,zero_mul])) h
  obtain ⟨I,d,c,w,b,H⟩ := best_exists hT
  obtain ⟨u,a,L,HB⟩ := H.layout
  have hs := pairing_count_total ρ hρ.valid
  rw [Fintype.card_fin] at hs
  exact ⟨_,from_marking hp hm hj ht hf (by omega) hP he hL L HB⟩

end FQHEResearch.PairedH03
