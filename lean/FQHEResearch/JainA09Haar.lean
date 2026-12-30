import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Paper I, §26. The Haar average of positive squares, with
independent input and coefficient-space Hilbert metrics. -/

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace FQHEResearch.JainA09Haar

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

noncomputable def whole (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] :
    PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

noncomputable abbrev normalized (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] := Measure.haarMeasure (whole G)

theorem mass : normalized G Set.univ = 1 :=
  Measure.haarMeasure_self (K₀:=whole G)

noncomputable def square (B : E →L[ℂ] F) : E →L[ℂ] E := (ContinuousLinearMap.adjoint B).comp B

noncomputable def average (A : G → E →L[ℂ] F) : E →L[ℂ] E :=
  ∫ g, square (A g) ∂normalized G

variable {A : G → E →L[ℂ] F}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem square_continuous (h : Continuous A) : Continuous (fun g => square (A g)) :=
  (ContinuousLinearMap.adjoint.continuous.comp h).clm_comp h

theorem average_apply (h : Continuous A) (x : E) :
    average A x = ∫ g, square (A g) x ∂normalized G := by
  have hi : Integrable (fun g => square (A g)) (normalized G) :=
    (square_continuous h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ((ContinuousLinearMap.apply ℂ E x).integral_comp_comm hi).symm

theorem average_form (h : Continuous A) (x : E) :
    (@inner ℂ _ _ x (average A x)).re = ∫ g, ‖A g x‖^2 ∂normalized G := by
  have hc := (square_continuous h).clm_apply (continuous_const (y:=x))
  have hi : Integrable (fun g => square (A g) x) (normalized G) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  rw [average_apply h]
  change L _ = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  change (@inner ℂ _ _ x (ContinuousLinearMap.adjoint (A g) (A g x))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re]

/-- Continuity and full support make the zero condition pointwise,
including at the identity and every finite product of rotations. -/
theorem average_zero (h : Continuous A) (x : E) :
    average A x = 0 ↔ ∀ g, A g x = 0 := by
  constructor
  · intro hz g
    have he := average_form h x
    rw [hz,inner_zero_right,Complex.zero_re] at he
    have hc : Continuous (fun g => ‖A g x‖^2) := (h.clm_apply continuous_const).norm.pow 2
    have hi : Integrable (fun g => ‖A g x‖^2) (normalized G) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    by_contra hn
    have hpos := integral_pos_of_integrable_nonneg_nonzero hc hi (fun y => sq_nonneg _)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
    exact hpos.ne he
  · intro h0
    rw [average_apply h]
    simp only [square,ContinuousLinearMap.comp_apply,h0,map_zero,integral_zero]

end FQHEResearch.JainA09Haar
