import FQHEResearch.ChargedC01Shell
import FQHEResearch.ChargedC01Restriction

/-! Propagation to every descendant at the actual flux, including
flux zero. The span being decomposed here is the capped U itself. -/

namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02LadderAlgebra
open JainA02UnitaryHighestSpan JainA01HighestProjection JainA05LocalRows
open JainA06 JainA10Separation

variable {k p F : ℕ} {q : Direction k F} {hp : 1 ≤ p}

set_option synthInstance.maxHeartbeats 80000 in
theorem Admissible.orthogonal (h : Admissible hp q)
    {x : H k F} (hx : x ∈ spherePart F (U k p)) : @inner ℂ _ _ q.v x = 0 := by
  have hw := U_invariant k F hp
  rw [← actual_physical_highest_span Finset.univ _ (spherePart_stable _ hw.raise)
    (spherePart_stable _ hw.lower) (spherePart_stable _ (fun _ hv => hw.z hv))] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,ell,r,⟨hra,hza⟩,rfl⟩ := hx
    cases r with
    | succ r =>
      rw [descent,transport_lower_adjoint,((peak_mem _ _ _).mp q.peak).1,inner_zero_left]
    | zero =>
      change @inner ℂ _ _ q.v v = 0
      obtain ⟨g,rfl⟩ := (physicalEquiv k F).surjective v
      by_cases hg : g = 0
      · rw [hg,(physicalEquiv k F).map_zero,inner_zero_right]
      rw [transport_apply,← map_smul,(physicalEquiv k F).injective.eq_iff] at hza
      obtain ⟨d,_,rfl⟩ := highest_actual_weight _ _ _ hg hza
      have hm : physicalEquiv k F g ∈ peakSpace Finset.univ d :=
        (peak_mem _ _ _).mpr ⟨hra,by rw [transport_apply,hza,map_smul]⟩
      by_cases he : q.m = d
      · exact h.peak g ((spherePart_mem _).mp hv) (he.symm ▸ hm)
      · exact Pass.distinct q hm he 0
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]

theorem Admissible.pass (h : Admissible hp q) (f : FluxSpace k F) (hf : f.val ∈ U k p) :
    Pass q (physicalEquiv _ _ f) := by
  intro r
  unfold descendant
  induction r generalizing f with
  | zero => exact h.orthogonal ((spherePart_mem f).mpr hf)
  | succ r ih =>
    rw [descent,← transport_raise_adjoint,transport_apply]
    exact ih _ ((U_invariant k F hp).raise f hf)

end FQHEResearch.ChargedC01
