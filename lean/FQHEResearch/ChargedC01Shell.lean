import FQHEResearch.JainA06ShellReading
import FQHEResearch.JainA05Eigenspace
import FQHEResearch.JainA05Alternant

/-! Paper II, (C.1). A separate large shell may be used for each
linear condition. Its Riesz direction is tested only at the specified
degree on physical highest weights with the correct exchange law. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA05RankStability.Exterior JainA05Eigenspace JainA05Alternant
open JainA08Occupation JainA06

variable {k n p F : ℕ}

def Represents (p : ℕ) (L : P k →ₗ[ℂ] ℂ) (q : Direction k F) : Prop :=
  ∀ f : FluxSpace k F, Statistics p f.val →
    physicalEquiv _ _ f ∈ peakSpace Finset.univ q.m →
    (reading q f.val = 0 ↔ L f.val = 0)

/-- The same kernel on peaks, allowing arbitrary nonzero normalizations.
A direction can vanish when the restricted functional vanishes. -/
def Admissible (hp : 1 ≤ p) (q : Direction k F) : Prop :=
  ∃ L : P k →ₗ[ℂ] ℂ, Represents p L q ∧ ∃ B, ∀ n ≥ B,
    ∃ a : Direction k (flux n p), a.m = q.m ∧ Represents p L a ∧
      Satisfies a (target n p hp)

/-- No upper bound on the body order. All physical spectator
coefficients are used, including the zero coefficients outside the cap. -/
theorem shell_reading (hp : 1 ≤ p) (a : Direction k (flux n p))
    (hk : k < N n) (hn : largeEnough p k a.m ≤ n+3)
    (hz : Satisfies a (target n p hp)) :
    Ugrade k p a.m ≤ LinearMap.ker (reading a) := by
  let f := ZtoFlux n p ⟨physicalNative n p,native_mem n p hp⟩
  obtain ⟨S,hS,u,⟨b⟩⟩ := some_frame hk
  let e := frame S hS
  rw [← physicalNative_slice (outsideFirst e b) hp a.m hn]
  apply Submodule.span_le.mpr
  rintro _ ⟨d,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,JainA05RankStability.Exterior.slice,reading_grade]
  change reading a (coefficient (outsideFirst e b) d f.val) = 0
  rw [coefficient_from_slices,map_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [map_smul,reading_inner,← sliceH_apply]
  have h := (subset_zero_iff _ _ _).mp (hz S) hS v 0
  change @inner ℂ _ _ a.v (sliceH e v (physicalEquiv _ _ f)) = 0 at h
  rw [h,smul_zero]

theorem Admissible.peak {hp : 1 ≤ p} {q : Direction k F} (h : Admissible hp q)
    (f : FluxSpace k F) (hf : f.val ∈ JainA05LocalRows.U k p)
    (hm : physicalEquiv k F f ∈ peakSpace Finset.univ q.m) :
    @inner ℂ _ _ q.v (physicalEquiv _ _ f) = 0 := by
  obtain ⟨L,hq,B,hB⟩ := h
  let n := B + largeEnough p k q.m + k + F
  obtain ⟨a,ha,hl,hz⟩ := hB n (by unfold n; omega)
  let g : FluxSpace k (flux n p) :=
    ⟨f.val,fun i => (f.prop i).trans (by unfold flux n; omega)⟩
  have hs := U_statistics hp hf
  rw [← reading_inner,hq f hs hm]
  have hr := (peak_flux_iff f).mp hm
  have hd := (weight_grade f).mp hr.2
  have hg : physicalEquiv _ _ g ∈ peakSpace Finset.univ a.m := by
    rw [ha,peak_flux_iff,weight_grade]
    have hr' := congrArg Subtype.val hr.1
    exact ⟨Subtype.ext hr',hd⟩
  apply (hl g hs hg).mp
  apply shell_reading hp a (by unfold N n; omega) (by rw [ha]; unfold n; omega) hz
  rw [ha]
  exact ⟨hf,hd⟩

end FQHEResearch.ChargedC01
