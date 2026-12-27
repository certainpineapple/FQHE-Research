import FQHEResearch.JainA06Direction

/-! §13. On the allowed subspace, it suffices to cover the highest
vectors below the threshold. Orthogonality then detects all descendants. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02UnitaryHighestSpan JainA01HighestProjection

variable {k M c p : ℕ} {I : Type} (Q : I → Direction k M)

noncomputable def excluded : Submodule ℂ (H k M) :=
  Submodule.span ℂ {x | ∃ i r, x = descendant (Q i) r}

theorem excluded_orthogonal (x : H k M) :
    x ∈ (excluded Q)ᗮ ↔ ∀ i, Pass (Q i) x := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i r => h _ (Submodule.subset_span ⟨i,r,rfl⟩),?_⟩
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,r,rfl⟩ := hy
    exact h i r
  | zero => exact inner_zero_left _
  | add y z _ _ hy hz => rw [inner_add_left,hy,hz,add_zero]
  | smul a y _ hy => rw [inner_smul_left,hy,mul_zero]

theorem excluded_le_low (hl : ∀ i, (Q i).m < c) :
    excluded Q ≤ lowRelativeSpan Finset.univ c := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,r,rfl⟩
  obtain ⟨g,hg⟩ := (physicalEquiv k M).surjective (Q i).v
  have ht := (Q i).peak
  rw [← hg,peak_flux_iff] at ht
  rw [descendant,← hg,transported_descent]
  exact Submodule.subset_span ⟨g,_,r,hl i,ht.1,ht.2,rfl⟩

def Covers (p c : ℕ) : Prop :=
  ∀ (f : FluxSpace k M) (d : ℕ), Before p f.val → f ≠ 0 →
    raiseFlux Finset.univ f = 0 →
    zFlux Finset.univ f = weightAt (N:=k) M Finset.univ d • f →
    d < c → ∃ (i : I) (a : ℂ), physicalEquiv k M f = a • (Q i).v

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
theorem before_decomposition (hc : Covers Q p c) :
    beforeSpace k p M ≤ excluded Q ⊔ highRelativeSpan Finset.univ c := by
  obtain ⟨hr,hl,hz⟩ := before_stable k p M
  rw [← actual_physical_highest_span _ _ hr hl hz]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,ell,r,⟨hr',hz'⟩,rfl⟩
  obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective v
  rw [before_mem] at hv
  rw [transport_apply,map_eq_zero_iff (physicalEquiv k M) (physicalEquiv k M).injective] at hr'
  rw [transport_apply,← map_smul,(physicalEquiv k M).injective.eq_iff] at hz'
  by_cases hn : f = 0
  · subst f
    rw [(physicalEquiv k M).map_zero]
    have he (j : ℕ) : descent (transport (lowerFlux Finset.univ)) j (0:H k M) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [descent,ih,map_zero]
    rw [he]
    exact Submodule.zero_mem _
  obtain ⟨d,_,rfl⟩ := highest_actual_weight _ _ _ hn hz'
  rcases lt_or_ge d c with hd|hd
  · obtain ⟨i,a,ha⟩ := hc f d hv hn hr' hz' hd
    have he (j : ℕ) : descent (transport (lowerFlux Finset.univ)) j (a • (Q i).v) =
        a • descendant (Q i) j := by
      unfold descendant
      induction j with
      | zero => rfl
      | succ j ih => rw [descent,ih,map_smul,descent]
    rw [ha,he]
    exact (le_sup_left : excluded Q ≤ _) ((excluded Q).smul_mem _
      (Submodule.subset_span ⟨i,r,rfl⟩))
  · rw [transported_descent]
    exact (le_sup_right : highRelativeSpan Finset.univ c ≤ _)
      (Submodule.subset_span ⟨f,d,r,hd,hr',hz',rfl⟩)

theorem pass_high_iff (hl : ∀ i, (Q i).m < c) (hc : Covers Q p c)
    {f : FluxSpace k M} (hf : Before p f.val) :
    (∀ i, Pass (Q i) (physicalEquiv k M f)) ↔
      physicalEquiv k M f ∈ highRelativeSpan Finset.univ c := by
  rw [← excluded_orthogonal]
  have ht : highRelativeSpan Finset.univ c ≤ (excluded Q)ᗮ :=
    (high_le_low_orthogonal _ _).trans (Submodule.orthogonal_le (excluded_le_low Q hl))
  refine ⟨fun h => ?_,fun h => ht h⟩
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp
    (before_decomposition Q hc ((before_mem f).mpr hf))
  have hn := (excluded Q)ᗮ.sub_mem h (ht hb)
  rw [← he,add_sub_cancel_right] at hn
  have hz : a = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hn a ha)
  rwa [← he,hz,zero_add]

end FQHEResearch.JainA06
