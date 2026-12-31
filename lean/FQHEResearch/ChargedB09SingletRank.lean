import FQHEResearch.ChargedB09ScreenRank
import FQHEResearch.ChargedB09FinalProbe

namespace FQHEResearch.ChargedB09
open Electronic Module Promotion JainA02OriginalSinglet

noncomputable def packSample : (Fin 4 → ℂ) →ₗ[ℂ] Sample where
  toFun x := ((x 0,x 1,x 2),x 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem packSample_injective : Function.Injective packSample := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun z : Sample => z.1.1) h
  · exact congrArg (fun z : Sample => z.1.2.1) h
  · exact congrArg (fun z : Sample => z.1.2.2) h
  · exact congrArg (fun z : Sample => z.2) h

noncomputable def physicalSample : Promotion.State 7 →ₗ[ℂ] Sample :=
  packSample.comp (inspect Electronic.spinZero)

theorem physicalSample_tuple (v : Promotion.State 7) :
    physicalSample v = ((point v p0,point v p1,point v p2),point v p3) := by
  change ((inspect Electronic.spinZero v ⟨0,by decide⟩,inspect Electronic.spinZero v ⟨1,by decide⟩,
    inspect Electronic.spinZero v ⟨2,by decide⟩),inspect Electronic.spinZero v ⟨3,by decide⟩) = _
  simp only [inspect_at regular0] <;> rfl

theorem physicalSample_rank {U : Submodule ℂ (Promotion.State 7)}
    (hu : U ≤ Electronic.physical Electronic.spinZero) :
    finrank ℂ (U.map physicalSample) = finrank ℂ U := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply zero_exact.detects _ (zero_exact.kills (hu (U.sub_mem a.property b.property)))
  rw [map_sub]
  apply sub_eq_zero.mpr
  exact packSample_injective he

/-- Every fixed-grade unrestricted single-promoted physical singlet
obeys the already verified missing-singlet functional, including
shells k>4 via exact SingleWeight and single_zero. -/
theorem physical_unrestricted_missing (v : Promotion.State 7)
    (hv : v ∈ flat 68 ⊓ F 2 7 3 1) : missing (physicalSample v) = 0 := by
  have hf := flat_iff.mp hv.1
  have hcut : v ∈ LinearMap.range (jointSynthesis (@oneK 14) (@oneH 14)) := by
    rw [← shellCut_one_eq_jointRange 14 (by decide) le_rfl,shellCut14_eq_unrestricted]
    exact hv.2
  have hk (p : OneTag 14) : oneK p ≤ 14 := Nat.le_of_lt_succ p.val.1.isLt
  have he : globalEuler v = MvPolynomial.C ((68-0 : ℤ):ℂ)*v := by simpa using hf.2.2.2
  obtain ⟨x,hx,hblocks⟩ := jointSynthesis_HW_lift (@oneK 14) (@oneH 14) hk 0 (by decide)
    v hcut hf.2.2.1 he
  rw [← hx,jointSynthesis_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro p _
  have hblock := hblocks p
  rcases p with ⟨⟨k,h⟩,hp⟩
  rcases hp with hp|hp
  · have hk2 : k=(2:Fin 15) := Fin.ext hp.1
    have hh0 : h=(0:Fin 2) := Fin.ext hp.2
    subst k
    subst h
    let z : ExteriorHilbert 2 0 := restrictBlock (@oneK 14) (@oneH 14) ⟨(2,0),Or.inl ⟨rfl,rfl⟩⟩ x
    change missing (physicalSample (exteriorSynthesis 2 0 z))=0
    have hs : Supported 2 0 0 (sparseExteriorVector 2 0 z) :=
      sparseExteriorVector_supported 2 0 0 z hblock.2
    have hz (r : ℕ) (hr : 1024≤r) : sparseExteriorVector 2 0 z r=0 := by
      by_cases hn : sparseExteriorVector 2 0 z r=0
      · exact hn
      · have hh := supported_ordinary_bound hs hn
        omega
    have h0 := (ordinary_highest_transfer 2 0 _ hz).mp hblock.1
    rw [physicalSample_tuple,
      point_ordinary_synthesis p0 (probeBoundCheck_spec (by decide +kernel)) z,
      point_ordinary_synthesis p1 (probeBoundCheck_spec (by decide +kernel)) z,
      point_ordinary_synthesis p2 (probeBoundCheck_spec (by decide +kernel)) z,
      point_ordinary_synthesis p3 (probeBoundCheck_spec (by decide +kernel)) z]
    change missing (sample ordinary (sparseExteriorVector 2 0 z))=0
    rw [missing_sample]
    exact ordinary_relation h0
  · have hh1 : h=(1:Fin 2) := Fin.ext hp.2.2
    subst h
    let z : ExteriorHilbert k.val 1 :=
      restrictBlock (@oneK 14) (@oneH 14) ⟨(k,1),Or.inr hp⟩ x
    change missing (physicalSample (exteriorSynthesis k.val 1 z))=0
    have hw := sparseExteriorVector_singleWeight k.val 0 z hblock.2
    by_cases h4 : k.val≤4
    · rw [physicalSample_tuple,
        point_single_synthesis k.val (by omega) p0 (probeBoundCheck_spec (by decide +kernel)) z,
        point_single_synthesis k.val (by omega) p1 (probeBoundCheck_spec (by decide +kernel)) z,
        point_single_synthesis k.val (by omega) p2 (probeBoundCheck_spec (by decide +kernel)) z,
        point_single_synthesis k.val (by omega) p3 (probeBoundCheck_spec (by decide +kernel)) z]
      change missing (sample (single k.val) (sparseExteriorVector k.val 1 z))=0
      rw [missing_sample]
      exact single_relation hp.1 hw hblock.1
    · have hz := single_zero (by omega : 4+0<k.val) hw hblock.1
      have hz' : z=0 := by
        ext S
        have hh := congrArg (fun f : ℕ → ℂ => f (configWord S.val)) hz
        change sparseExteriorVector k.val 1 z (configWord S.val)=0 at hh
        rw [sparseExteriorVector_at] at hh
        have he : z S/sqrtGauge S=0 := hh
        exact (div_eq_zero_iff.mp he).resolve_right (sqrtGauge_ne S)
      rw [hz',map_zero,map_zero,map_zero]

noncomputable def physicalSingletOne (d : ℕ) :=
  full ⊓ (flat 68 ⊓ cut 2 7 3 1 d)

noncomputable def physicalSingletTwo2 :=
  full ⊓ (flat 68 ⊓ cut 2 7 3 2 2)

noncomputable def physicalSingletUnrestricted :=
  full ⊓ (flat 68 ⊓ F 2 7 3 1)

local instance : FiniteDimensional ℂ (Electronic.physical Electronic.spinZero) := by
  unfold Electronic.physical
  infer_instance

local instance (d : ℕ) : FiniteDimensional ℂ (physicalSingletOne d) := by
  apply Submodule.finiteDimensional_of_le (S₂:=flat 68)
  exact inf_le_right.trans inf_le_left

local instance : FiniteDimensional ℂ physicalSingletTwo2 := by
  apply Submodule.finiteDimensional_of_le (S₂:=flat 68)
  exact inf_le_right.trans inf_le_left

local instance : FiniteDimensional ℂ physicalSingletUnrestricted := by
  apply Submodule.finiteDimensional_of_le (S₂:=flat 68)
  exact inf_le_right.trans inf_le_left

theorem unrestricted_singlet_upper : finrank ℂ physicalSingletUnrestricted ≤ 3 := by
  have hu : physicalSingletUnrestricted ≤ Electronic.physical Electronic.spinZero :=
    le_inf (inf_le_right.trans inf_le_left) inf_le_left
  have hRank := physicalSample_rank hu
  have hsub : physicalSingletUnrestricted.map physicalSample ≤ LinearMap.ker missing := by
    rintro _ ⟨v,hv,rfl⟩
    exact physical_unrestricted_missing v hv.2
  have hlt : physicalSingletUnrestricted.map physicalSample < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hm := hsub
    rw [he] at hm
    have hz : missing ((0,0,0),1)=0 := hm (Submodule.mem_top)
    norm_num [missing] at hz
  have ht := Submodule.finrank_lt_finrank_of_lt hlt
  have hd : finrank ℂ Sample = 4 := by simp [Sample,Three,Module.finrank_prod]
  rw [finrank_top,hd] at ht
  have hh : finrank ℂ (physicalSingletUnrestricted.map physicalSample) ≤ 3 :=
    Nat.le_of_lt_succ ht
  exact hRank ▸ hh

/-- Any actual physical HW whose original sparse contact readouts
vanish is a true zero mode by the existing independent calibration. -/
theorem singlet_passes_full (v : Promotion.State 7) (hv : v ∈ flat 68)
    (f : Probe → Row) (x : ℕ → ℂ) (hp : Passes f x)
    (he : ∀ p∈contacts, point v p = pairing (liftRows x) (f p)) : v∈full := by
  have ht : Electronic.test Electronic.spinZero v=0 := by
    apply (Electronic.test_iff (by decide +kernel) _).mpr
    intro g hg
    change g ∈ contacts.map one at hg
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hg
    rw [signal_one,he p hp']
    exact hp p hp'
  have hm : v∈filtered Electronic.spinZero := ⟨hv,ht⟩
  rw [← zero_exact.kernel] at hm
  exact hm.2

theorem ordinary_sample_mem_physical2 (x : ℕ → ℂ)
    (hs : Supported 2 0 0 x) (hh : Highest 0 x) (hp : Passes ordinary x) :
    sample ordinary x ∈ (physicalSingletOne 2).map physicalSample := by
  let z := normalizeSparse 2 0 x
  let y := exteriorSynthesis 2 0 z
  have hz (r : ℕ) (hr : 1024≤r) : x r=0 := by
    by_cases hn : x r=0
    · exact hn
    · have h := supported_ordinary_bound hs hn
      omega
  have hh' := (ordinary_highest_transfer 0 2 x hz).mp hh
  have hf : y∈flat 68 := normalizeSparse_flat 2 0 0 (by decide) (by decide) x hs hh'
  have he (p : Probe) (hb : boundedProbe p) :
      point y p = pairing (liftRows x) (ordinary p) := by
    rw [show y=exteriorSynthesis 2 0 z from rfl,point_ordinary_synthesis p hb,
      sparse_normalize_inverse 2 0 0 x hs]
  have hc : y∈cut 2 7 3 1 2 := by
    rw [← shellCut_eq_cut 1 2 le_rfl,shellCut_one_eq_jointRange 2 le_rfl (by decide)]
    exact sectorRange_le_jointRange (@oneK 2) (@oneH 2)
      (⟨(2,0),Or.inl ⟨rfl,rfl⟩⟩ : OneTag 2) ⟨z,rfl⟩
  have hfull := singlet_passes_full y hf ordinary x hp fun p hp' =>
    he p (spinZero_bounded.1 (one p) (List.mem_map.mpr ⟨p,hp',rfl⟩) (1,p) (by simp [one]))
  refine ⟨y,⟨hfull,hf,hc⟩,?_⟩
  calc
    _ = _ := physicalSample_tuple y
    _ = _ := by
      rw [he p0 (probeBoundCheck_spec (by decide +kernel)),he p1 (probeBoundCheck_spec (by decide +kernel)),
        he p2 (probeBoundCheck_spec (by decide +kernel)),he p3 (probeBoundCheck_spec (by decide +kernel))] <;> rfl

theorem single2_sample_mem_physical2 (x : ℕ → ℂ)
    (hs : Supported 2 1 0 x) (hh : Highest 2 x) (hp : Passes (single 2) x) :
    sample (single 2) x ∈ (physicalSingletOne 2).map physicalSample := by
  let z := normalizeSparse 2 1 x
  let y := exteriorSynthesis 2 1 z
  have hf : y∈flat 68 := normalizeSparse_flat 2 1 0 (by decide) (by decide) x hs hh
  have he (p : Probe) (hb : boundedProbe p) :
      point y p = pairing (liftRows x) (single 2 p) := by
    rw [show y=exteriorSynthesis 2 1 z from rfl,point_single_synthesis 2 (by decide) p hb,
      sparse_normalize_inverse 2 1 0 x hs]
  have hc : y∈cut 2 7 3 1 2 := by
    rw [← shellCut_eq_cut 1 2 le_rfl,shellCut_one_eq_jointRange 2 le_rfl (by decide)]
    exact sectorRange_le_jointRange (@oneK 2) (@oneH 2)
      (⟨(2,1),Or.inr ⟨le_rfl,le_rfl,rfl⟩⟩ : OneTag 2) ⟨z,rfl⟩
  have hfull := singlet_passes_full y hf (single 2) x hp fun p hp' =>
    he p (spinZero_bounded.1 (one p) (List.mem_map.mpr ⟨p,hp',rfl⟩) (1,p) (by simp [one]))
  refine ⟨y,⟨hfull,hf,hc⟩,?_⟩
  calc
    _ = _ := physicalSample_tuple y
    _ = _ := by
      rw [he p0 (probeBoundCheck_spec (by decide +kernel)),he p1 (probeBoundCheck_spec (by decide +kernel)),
        he p2 (probeBoundCheck_spec (by decide +kernel)),he p3 (probeBoundCheck_spec (by decide +kernel))] <;> rfl


theorem double2_sample_mem_physical2 (x : ℕ → ℂ)
    (hs : Supported 2 2 0 x) (hh : Highest 2 x) (hp : Passes double x) :
    sample double x ∈ physicalSingletTwo2.map physicalSample := by
  let z := normalizeSparse 2 2 x
  let y := exteriorSynthesis 2 2 z
  have hf : y∈flat 68 := normalizeSparse_flat 2 2 0 (by decide) (by decide) x hs hh
  have he (p : Probe) (hb : boundedProbe p) :
      point y p = pairing (liftRows x) (double p) := by
    rw [show y=exteriorSynthesis 2 2 z from rfl,point_double_synthesis p hb,
      sparse_normalize_inverse 2 2 0 x hs]
  have hc : y∈cut 2 7 3 2 2 := by
    rw [← shellCut_eq_cut 2 2 le_rfl,shellCut_two2_eq_jointRange]
    exact sectorRange_le_jointRange twoK twoH (2:TwoTag) ⟨z,rfl⟩
  have hfull := singlet_passes_full y hf double x hp fun p hp' =>
    he p (spinZero_bounded.1 (one p) (List.mem_map.mpr ⟨p,hp',rfl⟩) (1,p) (by simp [one]))
  refine ⟨y,⟨hfull,hf,hc⟩,?_⟩
  calc
    _ = _ := physicalSample_tuple y
    _ = _ := by
      rw [he p0 (probeBoundCheck_spec (by decide +kernel)),he p1 (probeBoundCheck_spec (by decide +kernel)),
        he p2 (probeBoundCheck_spec (by decide +kernel)),he p3 (probeBoundCheck_spec (by decide +kernel))] <;> rfl

theorem cut_promotion_mono (a b d : ℕ) (hab : a≤b) : cut 2 7 3 a d ≤ cut 2 7 3 b d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,S,hS,hw,rfl⟩
  exact Submodule.subset_span ⟨w,S,hS.trans hab,hw,rfl⟩

open States

noncomputable def witnessFrame : Three →ₗ[ℂ] Sample :=
  frame (sample ordinary (ket ℂ a)) (sample ordinary (ket ℂ b)) (sample (single 2) (ket ℂ c))

theorem witnessFrame_injective : Function.Injective witnessFrame :=
  frame_injective _ _ _ visible_a visible_b visible_c

theorem witnessFrame_physical2 :
    LinearMap.range witnessFrame ≤ (physicalSingletOne 2).map physicalSample := by
  rintro _ ⟨t,rfl⟩
  change t.1 • sample ordinary (ket ℂ a) + t.2.1 • sample ordinary (ket ℂ b) +
    t.2.2 • sample (single 2) (ket ℂ c) ∈ _
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (ordinary_sample_mem_physical2 _ a_valid a_highest (ordinary_passes _)))
    (Submodule.smul_mem _ _ (ordinary_sample_mem_physical2 _ b_valid b_highest (ordinary_passes _))))
    (Submodule.smul_mem _ _ (single2_sample_mem_physical2 _ c_valid c_highest (single_passes _)))

theorem witnessFrame_rank : finrank ℂ (LinearMap.range witnessFrame) = 3 := by
  rw [← (LinearEquiv.ofInjective _ witnessFrame_injective).finrank_eq]
  simp [Three,finrank_prod]

theorem physical_singlet_depth2 : finrank ℂ (physicalSingletOne 2) = 3 := by
  have hu : physicalSingletOne 2 ≤ physicalSingletUnrestricted :=
    inf_le_inf le_rfl (inf_le_inf le_rfl Promotion.cut_le)
  have hupper := (Submodule.finrank_mono hu).trans unrestricted_singlet_upper
  have hlow := Submodule.finrank_mono witnessFrame_physical2
  rw [witnessFrame_rank,physicalSample_rank
    (show physicalSingletOne 2 ≤ Electronic.physical Electronic.spinZero from
      le_inf (inf_le_right.trans inf_le_left) inf_le_left)] at hlow
  exact le_antisymm hupper hlow

theorem physical_singlet_depth3 : finrank ℂ (physicalSingletOne 3) = 3 := by
  have hu : physicalSingletOne 3 ≤ physicalSingletUnrestricted :=
    inf_le_inf le_rfl (inf_le_inf le_rfl Promotion.cut_le)
  have hupper := (Submodule.finrank_mono hu).trans unrestricted_singlet_upper
  have hl : physicalSingletOne 2 ≤ physicalSingletOne 3 :=
    inf_le_inf le_rfl (inf_le_inf le_rfl (Promotion.cut_mono (by decide)))
  have hlow := Submodule.finrank_mono hl
  rw [physical_singlet_depth2] at hlow
  exact le_antisymm hupper hlow

theorem physical_singlet_unrestricted : finrank ℂ physicalSingletUnrestricted = 3 := by
  have hl : physicalSingletOne 2 ≤ physicalSingletUnrestricted :=
    inf_le_inf le_rfl (inf_le_inf le_rfl Promotion.cut_le)
  have hlow := Submodule.finrank_mono hl
  rw [physical_singlet_depth2] at hlow
  exact le_antisymm unrestricted_singlet_upper hlow

theorem physical_singlet_double2 : finrank ℂ physicalSingletTwo2 = 4 := by
  have hu : physicalSingletTwo2 ≤ Electronic.physical Electronic.spinZero :=
    le_inf (inf_le_right.trans inf_le_left) inf_le_left
  letI : FiniteDimensional ℂ (Electronic.physical Electronic.spinZero) := by
    unfold Electronic.physical
    infer_instance
  have hupper : finrank ℂ physicalSingletTwo2 ≤ 4 := calc
    _ ≤ finrank ℂ (Electronic.physical Electronic.spinZero) := Submodule.finrank_mono hu
    _ = 4 := zero_exact.dimension
  have hs : physicalSingletOne 2 ≤ physicalSingletTwo2 :=
    inf_le_inf le_rfl (inf_le_inf le_rfl (cut_promotion_mono 1 2 2 (by decide)))
  have hframe : LinearMap.range witnessFrame ≤ physicalSingletTwo2.map physicalSample :=
    witnessFrame_physical2.trans (Submodule.map_mono hs)
  have hd : witness ∈ physicalSingletTwo2.map physicalSample :=
    double2_sample_mem_physical2 _ d_valid d_highest double_passes
  have hsep : witness ∉ LinearMap.range witnessFrame := by
    intro hw
    have hsub : LinearMap.range witnessFrame ≤ first (·≤2) := by
      rintro _ ⟨t,rfl⟩
      change t.1 • sample ordinary (ket ℂ a) + t.2.1 • sample ordinary (ket ℂ b) +
        t.2.2 • sample (single 2) (ket ℂ c) ∈ _
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_,a_valid,a_highest,ordinary_passes _,rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_,b_valid,b_highest,ordinary_passes _,rfl⟩))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨2,_,le_rfl,le_rfl,c_weight,c_highest,single_passes _,rfl⟩)))
    exact (witness_separates (·≤2)).2 (hsub hw)
  have hlt : LinearMap.range witnessFrame < physicalSingletTwo2.map physicalSample :=
    lt_of_le_of_ne hframe (fun he => hsep (by rw [he]; exact hd))
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  rw [witnessFrame_rank,physicalSample_rank hu] at hl
  exact le_antisymm hupper (Nat.succ_le_of_lt hl)

end FQHEResearch.ChargedB09
