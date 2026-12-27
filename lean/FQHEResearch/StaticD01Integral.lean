import FQHEResearch.StaticD01Lift
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Continuous contact amplitudes on the normalized sphere chart.
The extra copy of the second particle's coordinates integrates out to one. -/

namespace FQHEResearch.StaticD01
open MeasureTheory LinearMap
noncomputable section

abbrev Axis := Set.Icc (0 : ℝ) 1

def uniform : Measure Axis := (volume : Measure ℝ).comap Subtype.val

instance uniform_prob : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, comap_subtype_coe_apply measurableSet_Icc,
      Set.image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance uniform_support : uniform.IsOpenPosMeasure where
  open_pos := by
    rintro U hu ⟨x,hx⟩
    obtain ⟨ε,hε,hU⟩ := Metric.isOpen_iff.mp hu x hx
    rw [uniform, comap_subtype_coe_apply measurableSet_Icc]
    have hlt : max 0 (x.val - ε) < min 1 (x.val + ε) := by
      have := x.prop
      rcases this with ⟨h₁,h₂⟩
      exact max_lt (lt_min zero_lt_one (by linarith))
        (lt_min (by linarith) (by linarith))
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (show Set.Ioo (max 0 (x.val - ε)) (min 1 (x.val + ε)) ⊆ _ from ?_))
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    · rintro t ⟨ht,ht'⟩
      rcases max_lt_iff.mp ht with ⟨h₁,h₂⟩
      rcases lt_min_iff.mp ht' with ⟨h₃,h₄⟩
      refine ⟨⟨t, h₁.le, h₃.le⟩, hU ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      change -ε < t - x.val ∧ t - x.val < ε
      constructor <;> linarith

abbrev Sample (n : ℕ) := Fin n → Axis × Axis

/-- x = |v|² and φ/(2π) are independent uniform coordinates. -/
def sphere (n : ℕ) : Measure (Sample n) :=
  Measure.pi (fun _ => uniform.prod uniform)

instance sphere_prob (n : ℕ) : IsProbabilityMeasure (sphere n) := by
  unfold sphere
  infer_instance

instance sphere_support (n : ℕ) : (sphere n).IsOpenPosMeasure := by
  unfold sphere
  infer_instance

abbrev SphereField (n : ℕ) := C(Sample n, ℂ)

def realization (n : ℕ) : SphereField n →ₗ[ℂ] Lp ℂ 2 (sphere n) :=
  (ContinuousMap.toLp 2 (sphere n) ℂ).toLinearMap

theorem realization_injective (n : ℕ) : Function.Injective (realization n) :=
  ContinuousMap.toLp_injective (sphere n)

theorem sphere_inner {n : ℕ} (f g : SphereField n) :
    @inner ℂ _ _ (realization n f) (realization n g) =
      ∫ t, g t * star (f t) ∂sphere n :=
  MeasureTheory.ContinuousMap.inner_toLp (sphere n) f g

end
end FQHEResearch.StaticD01
