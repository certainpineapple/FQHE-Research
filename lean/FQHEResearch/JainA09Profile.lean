import FQHEResearch.JainA09Coefficients
import FQHEResearch.JainA09Internal
import FQHEResearch.JainA06Grade
import FQHEResearch.JainA05LocalKernel
import FQHEResearch.JainA01LocalRieszDirection

/-! Paper I, §§26–27. Intrinsic coefficient spaces before the
one-particle cutoff, including out-of-cap monomials in Eq. (22). -/

open MvPolynomial
namespace FQHEResearch.JainA09Profile
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA09Internal
open FQHEResearch.JainA09Coefficients

variable {k M p t : ℕ}

noncomputable def ell (p : ℕ) : P 5 →ₗ[ℂ] ℂ where
  toFun f := ∑ z : Bool × Bool, ellWeight p z * coeff (label16 p z.1 z.2) f
  map_add' f g := by simp only [coeff_add,mul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [coeff_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

noncomputable def profile (k p t : ℕ) : Submodule ℂ (P k) :=
  homogeneousSubmodule (Fin (k+1)) ℂ t ⊓ LinearMap.ker (raiseLinear Finset.univ) ⊓ K k p

noncomputable def allowedSix (p : ℕ) : Submodule ℂ (P 5) :=
  profile 5 p (sixCut p) ⊓ LinearMap.ker (ell p)

noncomputable def allowedFour (p : ℕ) : Submodule ℂ (P 3) := profile 3 p (6*p)

theorem profile_bound (k p t : ℕ) : profile k p t ≤ FluxSpace k t := by
  intro f hf i
  have hh : IsHomogeneous f t := hf.1.1
  exact (degreeOf_le_totalDegree f i).trans hh.totalDegree_le

theorem six_bound (p : ℕ) : allowedSix p ≤ FluxSpace 5 (sixCut p) :=
  inf_le_left.trans (profile_bound _ _ _)

theorem peak_flux (f : FluxSpace k M) (S : Finset (Fin (k+1))) (t : ℕ) :
    physicalEquiv _ _ f ∈ peakSpace S t ↔
      raiseFlux S f = 0 ∧ zFlux S f = weightAt M S t • f := by
  rw [peak_mem,transport_apply,transport_apply,← map_smul]
  simp only [map_eq_zero_iff _ (physicalEquiv k M).injective,(physicalEquiv k M).injective.eq_iff]

theorem profile_mem (f : FluxSpace k M) (p t : ℕ) :
    f.val ∈ profile k p t ↔
      physicalEquiv _ _ f ∈ peakSpace Finset.univ t ∧ Statistics p f.val ∧
      physicalEquiv _ _ f ∈ internal Finset.univ p := by
  rw [peak_flux,JainA06.weight_grade,internal_mem]
  simp only [Finset.subset_univ,forall_const,relativeH_mem]
  have hr : raiseLinear Finset.univ f.val = 0 ↔ raiseFlux Finset.univ f = 0 := by
    rw [Subtype.ext_iff]
    rfl
  rw [profile,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,hr,K_iff]
  change (IsHomogeneous f.val t ∧ _) ∧ _ ↔ _
  tauto

theorem profile_iff (x : H k M) (p t : ℕ) :
    polynomial k M x ∈ profile k p t ↔
      x ∈ peakSpace Finset.univ t ∧ Statistics p (polynomial k M x) ∧
      x ∈ internal Finset.univ p := by
  obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective x
  rw [polynomial_apply,profile_mem]

end FQHEResearch.JainA09Profile
