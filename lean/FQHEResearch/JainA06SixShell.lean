import FQHEResearch.JainA06Reduced

/-! §14. At the six-particle shell the two-dimensional A02 kernel
cannot lie in the A01 line. Take a nonzero Eq. (22) measurement there. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA02OriginalSixEmpty JainA02ActualCurve
open JainA01OriginalHamiltonian JainA01OriginalLocalBinding JainA01LocalRieszDirection

variable {p : ℕ}

theorem six_outside_line (hp : 1 ≤ p) :
    ∃ z : Z 0 p, ¬ ∃ a : ℂ, z.val = a • physicalNative 0 p := by
  classical
  obtain ⟨hw,hd,_⟩ := original_W_eq_Z 0 p hp
  rw [hw,(ZpairEquiv 0 p).finrank_eq] at hd
  by_contra h
  push_neg at h
  let V := Submodule.span ℂ ({physicalNative 0 p} : Set (P 5))
  have hle : Z 0 p ≤ V := by
    intro f hf
    obtain ⟨a,ha⟩ := h ⟨f,hf⟩
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  have hs : Module.finrank ℂ V ≤ 1 := by
    simpa [V] using finrank_span_le_card (R:=ℂ) ({physicalNative 0 p} : Set (P 5))
  have hu := (Submodule.finrank_mono hle).trans hs
  rw [hd] at hu
  omega

set_option maxHeartbeats 600000 in
theorem six_shell (hp : 1 ≤ p) :
    ∃ f : FluxSpace 5 (flux 0 p), Before p f.val ∧
      f.val ∈ relativeIdeal 0 Finset.univ (sixCut p) ∧
      ellLocal p (flux 0 p) (physicalEquiv _ _ f) ≠ 0 := by
  classical
  obtain ⟨z,hz⟩ := six_outside_line hp
  let f := ZtoFlux 0 p z
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  have hw := (original_W_eq_Z 0 p hp).1
  have hm : (JainActualPartial.particleComplexEquiv 2).symm f.val ∈ W 0 p := by
    rw [hw]
    exact ((ZpairEquiv 0 p).symm z).prop
  obtain ⟨hs,h0⟩ := ((original_Eq13 0 p hp g hg).2 f).mp hm
  have ht : ¬ ∀ S, QAt p S (physicalEquiv _ _ f) = 0 := by
    intro he
    apply hz
    exact (original_Eq31 0 p hp g 1 hg one_pos f hs).mp
      ((originalH_zero_iff p g 1 hg one_pos _).mpr ⟨h0,he⟩)
  rw [all_Q_iff_initial 0 p hp g hg f hs h0] at ht
  push_neg at ht
  obtain ⟨v,hv⟩ := ht
  let e := initialSplit 0
  have hL := (levels_H0 p g hg f).mp h0
  refine ⟨slice e v f,prefix_slice hs hL e v,?_,?_⟩
  · let S := Finset.univ.map (inside e)
    have he : S.card = 6 := by simp [S,N]
    have hh := original_six_channels_empty 0 p hp g hg f hs h0 S he
    have ho : inside e 0 ∈ S := Finset.mem_map_of_mem _ (Finset.mem_univ _)
    exact (slice_relative_iff e Finset.univ 0 (Finset.mem_univ _) (sixCut p) f).mp
      ((lowProjector_zero_iff S _ ho _ f).mp hh) v
  · rw [← sliceH_apply]
    exact hv

end FQHEResearch.JainA06
