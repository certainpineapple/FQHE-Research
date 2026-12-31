import FQHEResearch.ChargedB09ScreenReport
import FQHEResearch.ChargedB09CutRange
import FQHEResearch.ChargedB09SpinRanks

namespace FQHEResearch.ChargedB09
open Electronic Module Promotion JainA02OriginalSinglet

noncomputable def physicalPeakCut (S : Screen) (d : ℕ) :=
  flat (68-S.spin) ⊓ cut 2 7 3 1 d

/-- The physical image of the joint HW source lies in the original
sparse Screen.pool. A joint preimage is used before splitting blocks. -/
theorem report_peakCut_le_pool (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (hL : S.spin ≤ 68) (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 2) :
    (physicalPeakCut S d).map (report S) ≤ S.pool d := by
  rintro _ ⟨v,hv,rfl⟩
  have hf := (flat_iff.mp hv.1)
  have hcut : v ∈ LinearMap.range (jointSynthesis (@oneK d) (@oneH d)) := by
    rw [← shellCut_one_eq_jointRange d hd (by omega),shellCut_eq_cut 1 d hD]
    exact hv.2
  have hk (p : OneTag d) : oneK p ≤ 14 := by have := p.val.1.isLt; exact Nat.le_of_lt_succ this
  have he : globalEuler v = MvPolynomial.C ((68-S.spin : ℤ):ℂ)*v := by
    have hh : ((68-S.spin : ℤ):ℂ) = ((68-S.spin : ℕ):ℂ) := by
      rw [Nat.cast_sub hL]
      push_cast <;> rfl
    rw [hh]
    exact hf.2.2.2
  obtain ⟨x,hx,hblocks⟩ := jointSynthesis_HW_lift (@oneK d) (@oneH d) hk S.spin hL v hcut hf.2.2.1 he
  rw [← hx,jointSynthesis_apply,map_sum]
  apply Submodule.sum_mem
  intro p _
  have hblock := hblocks p
  rcases p with ⟨⟨k,h⟩,hp⟩
  rcases hp with hp|hp
  · have hk2 : k=(2:Fin 15) := Fin.ext hp.1
    have hh0 : h=(0:Fin 2) := Fin.ext hp.2
    subst k
    subst h
    let z : ExteriorHilbert 2 0 := restrictBlock (@oneK d) (@oneH d) ⟨(2,0),Or.inl ⟨rfl,rfl⟩⟩ x
    change report S (exteriorSynthesis 2 0 z) ∈ S.pool d
    have hs : Supported 2 0 S.spin (sparseExteriorVector 2 0 z) :=
      sparseExteriorVector_supported 2 0 S.spin z hblock.2
    have hz (r : ℕ) (hr : 1024≤r) : sparseExteriorVector 2 0 z r = 0 := by
      by_cases hz' : sparseExteriorVector 2 0 z r=0
      · exact hz'
      · have hh := supported_ordinary_bound hs hz'
        omega
    have h0 : Highest 0 (sparseExteriorVector 2 0 z) :=
      (ordinary_highest_transfer 2 0 _ hz).mp hblock.1
    rw [report_ordinary_synthesis S hr hb]
    exact Submodule.subset_span ⟨0,_,Or.inl rfl,h0,by simpa using hs,rfl⟩
  · have hh1 : h=(1:Fin 2) := Fin.ext hp.2.2
    subst h
    let z : ExteriorHilbert k.val 1 :=
      restrictBlock (@oneK d) (@oneH d) ⟨(k,1),Or.inr hp⟩ x
    change report S (exteriorSynthesis k.val 1 z) ∈ S.pool d
    have hk' : k.val≤d := hp.2.1
    rw [report_single_synthesis S hr hb k.val hp.1 (by omega)]
    exact S.admitted hp.1 hp.2.1 hblock.1
      (sparseExteriorVector_supported _ _ _ z hblock.2)

/-- The original sparse pool generators have genuine projected
polynomial preimages in the physical cutoff through depth three.
This uses the inverse supported sparse synthesis; it does not assume
every arbitrary HW input survives contacts. -/
theorem pool_le_report_peakCut (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (hL : S.spin ≤ 68) (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 3) :
    S.pool d ≤ (physicalPeakCut S d).map (report S) := by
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
    · apply shellCut_le_cut 1 d hD
      have hp : y ∈ LinearMap.range (exteriorSynthesis 2 0) := ⟨_,rfl⟩
      have hq := sectorRange_le_jointRange (@oneK d) (@oneH d)
        (⟨(2,0),Or.inl ⟨rfl,rfl⟩⟩ : OneTag d) hp
      rwa [← shellCut_one_eq_jointRange d hd (by omega)] at hq
    · rw [report_ordinary_synthesis S hr hb,sparse_normalize_inverse 2 0 S.spin x hs']
  · have hn : k≠0 := by omega
    have hs' : Supported k 1 S.spin x := by simpa [hn] using hs
    let y := exteriorSynthesis k 1 (normalizeSparse k 1 x)
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · exact normalizeSparse_flat k 1 S.spin (by omega) hL x hs' hw
    · apply shellCut_le_cut 1 d hD
      let p : OneTag d := ⟨(⟨k,by omega⟩,⟨1,by decide⟩),Or.inr ⟨hk,hkd,rfl⟩⟩
      have hp : y ∈ LinearMap.range (exteriorSynthesis (oneK p) (oneH p)) := ⟨_,rfl⟩
      have hq := sectorRange_le_jointRange (@oneK d) (@oneH d) p hp
      rwa [← shellCut_one_eq_jointRange d hd (by omega)] at hq
    · rw [report_single_synthesis S hr hb k hk (by omega),sparse_normalize_inverse k 1 S.spin x hs']

theorem peakCut_report_eq_pool2 (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (hL : S.spin≤68) :
    (physicalPeakCut S 2).map (report S) = S.pool 2 :=
  le_antisymm (report_peakCut_le_pool S hr hb hL 2 le_rfl le_rfl)
    (pool_le_report_peakCut S hr hb hL 2 le_rfl (by decide))

/-- Existing calibrated rank lemma now applies to the true physical
cut. No new finite-rank or contact certificates are executed. -/
theorem physicalPeak_rank2 (S : Screen) (h : Calibrated S) (hb : ScreenBounded S)
    (hL : S.spin≤68) :
    finrank ℂ (full ⊓ physicalPeakCut S 2 : Submodule ℂ (Promotion.State 7)) =
      finrank ℂ (S.survivors 2) := by
  rw [h.rank (U:=physicalPeakCut S 2) inf_le_left,peakCut_report_eq_pool2 S h.toRegular hb hL]
  rfl

theorem physicalPeak_rank3_lower (S : Screen) (h : Calibrated S) (hb : ScreenBounded S)
    (hL : S.spin≤68) :
    finrank ℂ (S.survivors 3) ≤
      finrank ℂ (full ⊓ physicalPeakCut S 3 : Submodule ℂ (Promotion.State 7)) := by
  rw [h.rank (U:=physicalPeakCut S 3) inf_le_left]
  apply Submodule.finrank_mono
  exact Submodule.comap_mono (pool_le_report_peakCut S h.toRegular hb hL 3 (by decide) le_rfl)

theorem physical_spinOne_depth2 :
    finrank ℂ (full ⊓ physicalPeakCut spinOne 2 : Submodule ℂ (Promotion.State 7)) = 2 := by
  rw [physicalPeak_rank2 spinOne one_exact spinOne_bounded (by decide),spin_one_rank]

theorem physical_spinTwo_depth2 :
    finrank ℂ (full ⊓ physicalPeakCut spinTwo 2 : Submodule ℂ (Promotion.State 7)) = 4 := by
  rw [physicalPeak_rank2 spinTwo two_exact spinTwo_bounded (by decide),spin_two_ranks.1]

theorem physical_spinTwo_depth3 :
    finrank ℂ (full ⊓ physicalPeakCut spinTwo 3 : Submodule ℂ (Promotion.State 7)) = 5 := by
  have hl := physicalPeak_rank3_lower spinTwo two_exact spinTwo_bounded (by decide)
  rw [spin_two_ranks.2] at hl
  letI : FiniteDimensional ℂ (Electronic.physical spinTwo) := by
    unfold Electronic.physical
    infer_instance
  have hu := Submodule.finrank_mono (show (full ⊓ physicalPeakCut spinTwo 3 : Submodule ℂ (Promotion.State 7)) ≤
    Electronic.physical spinTwo from le_inf (inf_le_right.trans inf_le_left) inf_le_left)
  rw [two_exact.dimension] at hu
  exact le_antisymm hu hl

end FQHEResearch.ChargedB09
