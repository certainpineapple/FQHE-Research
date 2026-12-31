import FQHEResearch.ChargedB09JointWindow

namespace FQHEResearch.ChargedB09
open Electronic Module Promotion

theorem pool_le_report_shellPeakCut (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (hL : S.spin ≤ 68) (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 3) :
    S.pool d ≤ (flat (68-S.spin) ⊓ shellCut 1 d).map (report S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,x,hk,hw,hs,rfl⟩
  rcases hk with rfl|⟨hk,hkd⟩
  · have hs' : Supported 2 0 S.spin x := by simpa using hs
    have hz (r : ℕ) (hr : 1024≤r) : x r=0 := by
      by_contra hn
      have he := supported_ordinary_bound hs' hn
      omega
    have hw' := (ordinary_highest_transfer 0 2 x hz).mp hw
    let y := exteriorSynthesis 2 0 (normalizeSparse 2 0 x)
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · exact normalizeSparse_flat 2 0 S.spin (by decide) hL x hs' hw'
    · have hp : y ∈ LinearMap.range (exteriorSynthesis 2 0) := ⟨_,rfl⟩
      have hq := sectorRange_le_jointRange (@oneK d) (@oneH d)
        (⟨(2,0),Or.inl ⟨rfl,rfl⟩⟩ : OneTag d) hp
      rwa [← shellCut_one_eq_jointRange d hd (by omega)] at hq
    · rw [report_ordinary_synthesis S hr hb,sparse_normalize_inverse 2 0 S.spin x hs']
  · have hn : k≠0 := by omega
    have hs' : Supported k 1 S.spin x := by simpa [hn] using hs
    let y := exteriorSynthesis k 1 (normalizeSparse k 1 x)
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · exact normalizeSparse_flat k 1 S.spin (by omega) hL x hs' hw
    · let p : OneTag d := ⟨(⟨k,by omega⟩,⟨1,by decide⟩),Or.inr ⟨hk,hkd,rfl⟩⟩
      have hp : y ∈ LinearMap.range (exteriorSynthesis (oneK p) (oneH p)) := ⟨_,rfl⟩
      have hq := sectorRange_le_jointRange (@oneK d) (@oneH d) p hp
      rwa [← shellCut_one_eq_jointRange d hd (by omega)] at hq
    · rw [report_single_synthesis S hr hb k hk (by omega),sparse_normalize_inverse k 1 S.spin x hs']

theorem shellPeak_rank3_lower (S : Screen) (h : Calibrated S) (hb : ScreenBounded S)
    (hL : S.spin≤68) :
    finrank ℂ (S.survivors 3) ≤ finrank ℂ (jointPeak (shellCut 1 3) S.spin) := by
  unfold jointPeak
  have hRank := h.rank (U:=flat (68-S.spin) ⊓ shellCut 1 3) inf_le_left
  refine le_trans ?_ (le_of_eq hRank.symm)
  apply Submodule.finrank_mono
  exact Submodule.comap_mono (pool_le_report_shellPeakCut S h.toRegular hb hL 3 (by decide) le_rfl)

end FQHEResearch.ChargedB09
