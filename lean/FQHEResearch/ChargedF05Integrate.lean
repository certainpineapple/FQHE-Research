import FQHEResearch.ChargedF05Chamber
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic

/-! W.F. Integration over an ordered chamber by slicing parallel to
the selected coordinate. No boundary regularity of a simplex is used. -/

open Set Function MeasureTheory
namespace FQHEResearch.OrbitalWindow

variable {n d : ℕ}

theorem chamber_integrable {f : (Fin d → ℝ) → ℂ} (h : Continuous f) :
    IntegrableOn f (chamber d) := by
  refine (h.integrableOn_Icc (a:=(0 : Fin d → ℝ)) (b:=fun _ => 1)).mono_set ?_
  exact fun x hx => ⟨fun i => (hx.1 i).1.le,fun i => (hx.1 i).2.le⟩

theorem chamber_primitive (f H : (Fin (n+1) → ℝ) → ℂ) (i : Fin (n+1))
    (hf : Continuous f) (hH : Continuous H)
    (hz : ∀ x t, ends x i t → H (update x i t) = 0)
    (hd : ∀ x t, 0 < t → t < 1 →
      HasDerivAt (fun s => H (update x i s)) (f (update x i t)) t) :
    ∫ x in chamber (n+1), f x = 0 := by
  let F := (chamber (n+1)).indicator f
  have hF : Integrable F := (integrable_indicator_iff
    (chamber_open _).measurableSet).mpr (chamber_integrable hf)
  have line (x : Fin (n+1) → ℝ) (hx : x ∈ chamber (n+1)) :
      ∫ t : ℝ, F (update x i t) = 0 := by
    obtain ⟨a,b,ha,hab,hb,ha',hb',he⟩ := fiber x i hx
    have hu : Continuous (fun t : ℝ => update x i t) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j; simp only [update_self]; exact continuous_id
      · simp only [update_of_ne h]; exact continuous_const
    have ht : (fun t => F (update x i t)) =
        (Ioo a b).indicator (fun t => f (update x i t)) := by
      rw [← he]; rfl
    rw [ht,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hH.comp hu).continuousOn
      (fun t h => hd x t (ha.trans_lt h.1) (h.2.trans_le hb))
      ((hf.comp hu).intervalIntegrable _ _)]
    simp [Function.comp_def,hz x _ ha',hz x _ hb']
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  rw [← integral_indicator (chamber_open _).measurableSet,← hem.integral_comp e.measurableEmbedding F,
    Measure.volume_eq_prod,integral_prod_symm]
  · suffices ∀ y : Fin n → ℝ, (∫ t : ℝ, F (e (t,y))) = 0 by simp [this]
    intro y
    by_cases h : ∃ t, e (t,y) ∈ chamber (n+1)
    · obtain ⟨s,hs⟩ := h
      have he (t : ℝ) : e (t,y) = update (e (s,y)) i t := by
        funext j
        cases j using i.succAboveCases <;>
          simp [e,Fin.insertNthEquiv,update_of_ne (Fin.succAbove_ne _ _)]
      simpa only [← he] using line _ hs
    · push_neg at h
      simp [F,h]
  · have hi := (hem.integrable_comp_emb e.measurableEmbedding).mpr hF
    rwa [Measure.volume_eq_prod] at hi

end FQHEResearch.OrbitalWindow
