import FQHEResearch.JainA06ShellSlices

/-! §14. At a sufficiently large shell any fixed low-body multiplet
killing the native state is orthogonal to the corresponding homogeneous
part of the entire local clustering space. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA05RankStability.Exterior JainA05LocalEquality

variable {k n p M : ℕ}

noncomputable def reading (q : Direction k M) : P k →ₗ[ℂ] ℂ where
  toFun f := ∑ a : Config k M, star (coeffVector ((physicalEquiv k M).symm q.v) a) *
    configWeight k M a * coeff (configExponent a) f
  map_add' f g := by simp only [coeff_add,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [coeff_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem reading_inner (q : Direction k M) (f : FluxSpace k M) :
    reading q f.val = @inner ℂ _ _ q.v (physicalEquiv k M f) := by
  conv_rhs => arg 1; rw [← (physicalEquiv k M).apply_symm_apply q.v]
  rw [physical_inner]
  rfl

theorem reading_grade (q : Direction k M) (f : P k) :
    reading q (homogeneousComponent q.m f) = reading q f := by
  let g := (physicalEquiv k M).symm q.v
  have hg : physicalEquiv k M g ∈ peakSpace Finset.univ q.m := by
    rw [show physicalEquiv k M g = q.v from (physicalEquiv k M).apply_symm_apply _]
    exact q.peak
  have hd := (weight_grade g).mp ((peak_flux_iff g).mp hg).2
  unfold reading
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_homogeneousComponent]
  split
  · rfl
  next he =>
    have hh : coeffVector g a = 0 := hd.coeff_eq_zero he
    simp only [show coeffVector ((physicalEquiv k M).symm q.v) a = 0 from hh,
      star_zero,zero_mul]

def largeEnough (p k t : ℕ) :=
  (p+1)*(k+1)+(t+(k+1)-p*(k+1).choose 2+1)+2

theorem large_reading (hp : 1 ≤ p) (hl : 1 ≤ k) (hu : k ≤ 4)
    (q : Direction k (flux n p)) (hn : largeEnough p k q.m ≤ n+3)
    {F : FluxSpace (N n) (flux n p)} (hF : F.val = physicalNative n p)
    (hz : Satisfies q (physicalEquiv _ _ F)) :
    ∀ f ∈ K k p, IsHomogeneous f q.m → reading q f = 0 := by
  obtain ⟨S,hS,u,⟨b⟩⟩ := some_frame (show k < N n by unfold N; omega)
  let e := frame S hS
  have he := physicalNative_slice (outsideFirst e b) hp q.m hn
  have hle : Ugrade k p q.m ≤ LinearMap.ker (reading q) := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,JainA05RankStability.Exterior.slice,
      reading_grade,← hF]
    change reading q (coefficient (outsideFirst e b) d F.val) = 0
    rw [coefficient_from_slices,map_sum]
    apply Finset.sum_eq_zero
    intro v _
    rw [map_smul,reading_inner,← sliceH_apply]
    have h := (subset_zero_iff _ _ _).mp (hz S) hS v 0
    change @inner ℂ _ _ q.v (sliceH e v (physicalEquiv _ _ F)) = 0 at h
    rw [h,smul_zero]
  intro f hf hd
  exact hle ⟨(U_eq_K k p hp hl hu).symm ▸ hf,hd⟩

end FQHEResearch.JainA06
