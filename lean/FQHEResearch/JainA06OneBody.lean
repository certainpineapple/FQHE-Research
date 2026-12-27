import FQHEResearch.JainA06Reduced

/-! Even if one-body terms are allowed, a nonzero one is impossible
when matching the nonempty two-particle kernel. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02HighestWeightDegree JainA01HighestProjection

variable {M d : ℕ}

theorem one_constant (f : FluxSpace 0 M) (hr : raiseFlux Finset.univ f = 0) :
    ∃ a, f.val = C a := by
  have he : clusterRaise Finset.univ f.val = 0 := congrArg Subtype.val hr
  have hd : chargedPartial 0 f.val = 0 := by
    simpa [clusterRaise,vectorField,Fin.sum_univ_succ] using he
  have hz : f.val.totalDegree = 0 := by
    apply (totalDegree_eq_zero_iff _ _).mpr
    intro a ha i
    have hi : i = 0 := by omega
    rw [hi]
    exact derivative_zero_exponent _ _ hd a (mem_support_iff.mp ha)
  exact ⟨_,totalDegree_eq_zero_iff_eq_C.mp hz⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem one_multiple (q : Direction 0 M) (hq : q.v ≠ 0)
    {x : H 0 M} (hr : transport (raiseFlux Finset.univ) x = 0) :
    ∃ a : ℂ, x = a • q.v := by
  obtain ⟨f,rfl⟩ := (physicalEquiv 0 M).surjective x
  obtain ⟨g,hg⟩ := (physicalEquiv 0 M).surjective q.v
  have hp := q.peak
  rw [← hg,peak_flux_iff] at hp
  rw [transport_apply,map_eq_zero_iff (physicalEquiv 0 M) (physicalEquiv 0 M).injective] at hr
  obtain ⟨a,ha⟩ := one_constant f hr
  obtain ⟨b,hb⟩ := one_constant g hp.1
  have hn : b ≠ 0 := by
    intro h
    have he : g = 0 := Subtype.ext (by rw [hb,h,map_zero]; rfl)
    exact hq (by rw [← hg,he,(physicalEquiv 0 M).map_zero])
  refine ⟨a/b,?_⟩
  rw [← hg,← map_smul]
  apply congrArg (physicalEquiv 0 M)
  apply Subtype.ext
  change f.val = (a/b) • g.val
  rw [ha,hb,smul_eq_C_mul,← map_mul,div_mul_cancel₀ _ hn]

theorem one_pass_zero (q : Direction 0 M) (hq : q.v ≠ 0)
    {x : H 0 M} (h : Pass q x) : x = 0 := by
  have ht := actual_physical_highest_span (M:=M) (N:=0) Finset.univ ⊤
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
  have hx : x ∈ excluded (fun _ : Unit => q) := by
    suffices (⊤ : Submodule ℂ (H 0 M)) ≤ excluded (fun _ : Unit => q) from this Submodule.mem_top
    rw [← ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,_,_,r,⟨hr,_⟩,rfl⟩
    obtain ⟨a,rfl⟩ := one_multiple q hq hr
    have he : descent (transport (lowerFlux Finset.univ)) r (a • q.v) = a • descendant q r := by
      unfold descendant
      induction r with
      | zero => rfl
      | succ r ih => rw [descent,ih,map_smul,descent]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(),r,rfl⟩)
  have ho := (excluded_orthogonal (fun _ : Unit => q) x).mpr (fun _ => h)
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho x hx)

theorem pass_of_zero {k : ℕ} {q : Direction k M} (hq : q.v = 0) (x : H k M) :
    Pass q x := by
  intro r
  have he : descendant q r = 0 := by
    unfold descendant
    induction r with
    | zero => exact hq
    | succ r ih => rw [descent,ih,map_zero]
  rw [he,inner_zero_left]

end FQHEResearch.JainA06
