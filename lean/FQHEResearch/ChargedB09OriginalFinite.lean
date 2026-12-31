import FQHEResearch.ChargedB09TotalAssembly

/-! Literal terminal assembly of the indexed B09 statement, not a new
rank certificate. The actual double-promoted input is retained as a
witness in the pure (2,2) exterior sector, not merely in the relaxed cut.
All imported proof candidates must be independently kernel-accepted first. -/
namespace FQHEResearch.ChargedB09
open Electronic Module Promotion States

noncomputable section

theorem depth3_eq_unrestricted : stage 1 3 = unrestricted 1 := by
  letI := level_finite 1 2 2 1
  apply Submodule.eq_of_le_of_finrank_eq (stage_le 1 3)
  rw [single_dimensions_exact.1,single_dimensions_exact.2]

theorem literal_double_singlet :
    ∃ y : Promotion.State 7,
      y ∈ LinearMap.range (exteriorSynthesis 2 2) ∧
      y ∈ full ∧ y ∈ flat 68 ∧ y ∈ stage 2 2 ∧ y ∉ unrestricted 1 := by
  let x : ℕ → ℂ := ket ℂ d
  let z := normalizeSparse 2 2 x
  let y := exteriorSynthesis 2 2 z
  have hs : Supported 2 2 0 x := d_valid
  have hh : Highest 2 x := d_highest
  have hp : Passes double x := double_passes
  have hf : y ∈ flat 68 := normalizeSparse_flat 2 2 0 (by decide) (by decide) x hs hh
  have he (p : Probe) (hb : boundedProbe p) : point y p = pairing (liftRows x) (double p) := by
    rw [show y=exteriorSynthesis 2 2 z from rfl,point_double_synthesis p hb,
      sparse_normalize_inverse 2 2 0 x hs]
  have hc : y ∈ cut 2 7 3 2 2 := by
    rw [← shellCut_eq_cut 2 2 le_rfl,shellCut_two2_eq_jointRange]
    exact sectorRange_le_jointRange twoK twoH (2:TwoTag) ⟨z,rfl⟩
  have hfull := singlet_passes_full y hf double x hp fun p hp' =>
    he p (spinZero_bounded.1 (one p) (List.mem_map.mpr ⟨p,hp',rfl⟩) (1,p) (by simp [one]))
  refine ⟨y,⟨z,rfl⟩,hfull,hf,⟨hfull,hc⟩,?_⟩
  intro hy
  have hz := physical_unrestricted_missing y ⟨hf,hy.2⟩
  have hw : physicalSample y = witness := by
    rw [physicalSample_tuple,he p0 (probeBoundCheck_spec (by decide +kernel)),
      he p1 (probeBoundCheck_spec (by decide +kernel)),he p2 (probeBoundCheck_spec (by decide +kernel)),
      he p3 (probeBoundCheck_spec (by decide +kernel))]
    rfl
  rw [hw,witness_missing] at hz
  norm_num at hz

theorem original_B09_finite :
    finrank ℂ (unrestricted 0) = 45 ∧
    finrank ℂ (stage 1 2) = 54 ∧
    finrank ℂ (stage 1 3) = 59 ∧
    finrank ℂ (unrestricted 1) = 59 ∧
    stage 1 3 = unrestricted 1 ∧
    unrestricted 2 = full ∧ finrank ℂ full = 60 ∧
    finrank ℂ physicalSingletUnrestricted = 3 ∧
    finrank ℂ physicalSingletTwo2 = 4 ∧
    (∃ y : Promotion.State 7,
      y ∈ LinearMap.range (exteriorSynthesis 2 2) ∧
      y ∈ full ∧ y ∈ flat 68 ∧ y ∈ stage 2 2 ∧ y ∉ unrestricted 1) :=
  ⟨dimension_ordinary,depth2_dimension_exact,single_dimensions_exact.1,
    single_dimensions_exact.2,depth3_eq_unrestricted,double_unrestricted_eq_full,
    dimension_full,physical_singlet_unrestricted,physical_singlet_double2,literal_double_singlet⟩

end
end FQHEResearch.ChargedB09
