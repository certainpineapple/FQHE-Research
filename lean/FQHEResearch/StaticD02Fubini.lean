import FQHEResearch.StaticD01Integral
import FQHEResearch.ChargedB01TensorIteratedIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact agreement of D.1 product measure and B01 iterated chart integration. -/

namespace FQHEResearch.StaticD02
open StaticD01 MeasureTheory JainSphereProjectionActual
noncomputable section

def radius {n : ℕ} (s : Sample n) (i : Fin n) : ℝ := (s i).1.val

def phase {n : ℕ} (s : Sample n) (i : Fin n) : ℝ := 2 * Real.pi * (s i).2.val

theorem uniform_integral (f : ℝ → ℂ) :
    ∫ x, f x.val ∂uniform = ∫ x in (0 : ℝ)..1, f x := by
  rw [uniform, integral_subtype_comap measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

theorem chart_integral (f : ℝ → ℝ → ℂ)
    (hf : Integrable (fun s : Axis × Axis => f s.1.val (2 * Real.pi * s.2.val))
      (uniform.prod uniform)) :
    (∫ s : Axis × Axis, f s.1.val (2 * Real.pi * s.2.val) ∂uniform.prod uniform) =
      chargedB01ChartIntegral f := by
  rw [integral_prod _ hf, chargedB01ChartIntegral, chartInner]
  simp only [star_one, one_mul]
  have ht (x : ℝ) : (∫ y, f x (2 * Real.pi * y.val) ∂uniform) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f x φ) / ((2 * Real.pi : ℝ) : ℂ) := by
    rw [uniform_integral (fun t => f x (2 * Real.pi * t)),
      intervalIntegral.integral_comp_mul_left _ (by positivity : 2 * Real.pi ≠ 0),
      mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  simp_rw [ht]
  exact uniform_integral fun x => (∫ φ in (0 : ℝ)..(2 * Real.pi), f x φ) /
    ((2 * Real.pi : ℝ) : ℂ)

theorem split_chart {n : ℕ} (f : Sample (n+1) → ℂ) (hf : Continuous f) :
    (∫ s, f s ∂sphere (n+1)) =
    (∫ a : Axis × Axis, (∫ s, f (Fin.cons a s) ∂sphere n) ∂uniform.prod uniform) ∧
    Integrable (fun a : Axis × Axis => ∫ s, f (Fin.cons a s) ∂sphere n)
      (uniform.prod uniform) := by
  have h : Continuous (fun p : (Axis × Axis) × Sample n => f (Fin.cons p.1 p.2)) :=
    hf.comp (Continuous.finCons (π := fun _ : Fin (n+1) => Axis × Axis) continuous_fst continuous_snd)
  have hi := h.integrable_of_hasCompactSupport (μ := (uniform.prod uniform).prod (sphere n))
    (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, hi.integral_prod_left⟩
  rw [← integral_prod _ hi]
  unfold sphere
  rw [← ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => uniform.prod uniform) 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk]
  rfl

theorem tensor_integral (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ)
    (h : Continuous (fun s : Sample n => F (radius s) (phase s))) :
    (∫ s : Sample n, F (radius s) (phase s) ∂sphere n) = chargedB01TensorIntegral n F := by
  induction n with
  | zero =>
    have he (s : Sample 0) : F (radius s) (phase s) = F Fin.elim0 Fin.elim0 := by
      rw [Subsingleton.elim (radius s) Fin.elim0, Subsingleton.elim (phase s) Fin.elim0]
    simp [he, chargedB01TensorIntegral, measureReal_def]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := split_chart _ h
    let G (x φ : ℝ) (y ψ : Fin n → ℝ) := F (Fin.cons x y) (Fin.cons φ ψ)
    have he (a : Axis × Axis) (s : Sample n) :
        F (radius (Fin.cons a s)) (phase (Fin.cons a s)) =
          G a.1.val (2 * Real.pi * a.2.val) (radius s) (phase s) := by
      unfold G
      congr 1 <;> funext i <;> cases i using Fin.cases <;> simp [radius,phase]
    have ht (a : Axis × Axis) :
        (∫ s, F (radius (Fin.cons a s)) (phase (Fin.cons a s)) ∂sphere n) =
        chargedB01TensorIntegral n (G a.1.val (2 * Real.pi * a.2.val)) := by
      simp_rw [he]
      apply ih
      simp_rw [← he]
      exact h.comp (Continuous.finCons (π := fun _ : Fin (n+1) => Axis × Axis) continuous_const continuous_id)
    rw [h₁, chargedB01TensorIntegral]
    simp_rw [ht] at h₂ ⊢
    exact chart_integral (fun x φ => chargedB01TensorIntegral n (G x φ)) h₂

end
end FQHEResearch.StaticD02
