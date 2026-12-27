import FQHEResearch.JainA06ShellSlices

/-! The allowed k-particle space at a given flux is rotation invariant.
It suffices to test the local direction on the peaks of equal spin. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA02UnitaryHighestSpan JainA01LocalStatistics

variable {k n p M : ℕ}

noncomputable def localK (k p M : ℕ) :=
  (K k p).comap ((FluxSpace k M).subtype.comp (physicalEquiv k M).symm.toLinearMap)

theorem localK_mem (f : FluxSpace k M) :
    physicalEquiv k M f ∈ localK k p M ↔ f.val ∈ K k p := by
  change ((physicalEquiv k M).symm (physicalEquiv k M f)).val ∈ K k p ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem localK_stable (k p M : ℕ) :
    Stable (transport (raiseFlux Finset.univ)) (localK k p M) ∧
    Stable (transport (lowerFlux Finset.univ)) (localK k p M) ∧
    Stable (transport (zFlux Finset.univ)) (localK k p M) := by
  refine ⟨?_,?_,?_⟩ <;> intro v hv <;>
    obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective v <;>
    rw [transport_apply,localK_mem] <;> rw [localK_mem] at hv
  · refine ⟨stats_commute _ permFlux_raise f hv.1,?_⟩
    exact fun S h o ho => proper_vector (a:=0) (by decide) (hv.2 S h o ho)
  · refine ⟨stats_commute _ permFlux_lower f hv.1,?_⟩
    intro S h o ho
    have H := hv.2 S h o ho
    change clusterLower M Finset.univ f.val ∈ _
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ H) (proper_vector (a:=2) (by decide) H)
  · refine ⟨stats_commute _ permFlux_z f hv.1,?_⟩
    intro S h o ho
    have H := hv.2 S h o ho
    change clusterTwiceZ M Finset.univ f.val ∈ _
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ H)
      (Ideal.mul_mem_left _ _ (proper_vector (a:=1) (by decide) H))

def KTest (p : ℕ) (q : Direction k M) :=
  ∀ f : FluxSpace k M, f.val ∈ K k p → physicalEquiv k M f ∈ peakSpace Finset.univ q.m →
    @inner ℂ _ _ q.v (physicalEquiv k M f) = 0

set_option synthInstance.maxHeartbeats 80000 in
theorem KTest.orthogonal {q : Direction k M} (h : KTest p q)
    {x : H k M} (hx : x ∈ localK k p M) : @inner ℂ _ _ q.v x = 0 := by
  obtain ⟨hr,hl,hz⟩ := localK_stable k p M
  rw [← actual_physical_highest_span _ _ hr hl hz] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,ell,r,⟨hra,hza⟩,rfl⟩ := hx
    cases r with
    | succ r =>
      rw [descent,transport_lower_adjoint,((peak_mem _ _ _).mp q.peak).1,inner_zero_left]
    | zero =>
      change @inner ℂ _ _ q.v v = 0
      obtain ⟨g,rfl⟩ := (physicalEquiv k M).surjective v
      by_cases hg : g = 0
      · rw [hg,(physicalEquiv k M).map_zero,inner_zero_right]
      rw [transport_apply,← map_smul,(physicalEquiv k M).injective.eq_iff] at hza
      obtain ⟨d,_,rfl⟩ := highest_actual_weight _ _ _ hg hza
      have hp : physicalEquiv k M g ∈ peakSpace Finset.univ d :=
        (peak_mem _ _ _).mpr ⟨hra,by rw [transport_apply,hza,map_smul]⟩
      by_cases he : q.m = d
      · exact h g ((localK_mem _).mp hv) (he.symm ▸ hp)
      · exact Pass.distinct q hp he 0
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]

theorem KTest.pass {q : Direction k M} (h : KTest p q)
    {x : H k M} (hx : x ∈ localK k p M) : Pass q x := by
  intro r
  unfold descendant
  induction r generalizing x with
  | zero => exact h.orthogonal hx
  | succ r ih =>
    rw [descent,← transport_raise_adjoint]
    exact ih ((localK_stable k p M).1 x hx)

theorem KTest.satisfies {q : Direction k M} (h : KTest p q)
    {f : FluxSpace n M} (hf : f.val ∈ K n p) : Satisfies q (physicalEquiv n M f) := by
  intro S
  rw [subset_zero_iff]
  intro hs v
  apply h.pass
  rw [sliceH_apply,localK_mem]
  let e := frame S hs
  refine ⟨slice_stats _ _ hf.1,?_⟩
  intro T ht o ho
  have ha : T.map (inside e) ∈ activeClusters n := by
    simpa [activeClusters] using ht
  apply (slice_relative_iff e T o ho _ f).mp _ v
  simpa only [Finset.card_map] using hf.2 _ ha (inside e o) (Finset.mem_map_of_mem _ ho)

end FQHEResearch.JainA06
