import FQHEResearch.ChargedB01FourierExtraction

open MeasureTheory
open scoped BigOperators Interval
namespace FQHEResearch
open JainSphereProjectionActual JainSphereChart JainSphereAngular

theorem chargedB01Radial_continuous (r s : ℕ) :
    Continuous (radialAmp r s) := by
  unfold radialAmp
  fun_prop

theorem chargedB01Mode_angular_continuous (r s : ℕ) (k : ℤ) (x : ℝ) :
    Continuous (chartMode r s k x) :=
  continuous_const.mul (chargedB01Angular_continuous k)

/-- Finite exact sums of analytic chart monomials have the actual
orthogonal inner-product coefficients given by linear extension.
The two measure integrals are expanded separately, with integrability
proved from continuous angular/radial factors. -/
theorem chargedB01ChartInner_finite {I : Type*} [Fintype I]
    (r s : ℕ) (k : ℤ) (R S : I→ℕ) (K : I→ℤ) (c : I→ℂ) :
    chartInner (chartMode r s k)
      (fun x φ=>∑ i,c i*chartMode (R i) (S i) (K i) x φ) =
      ∑ i,c i*chartInner (chartMode r s k) (chartMode (R i) (S i) (K i)) := by
  classical
  let d : ℂ := ((2*Real.pi:ℝ):ℂ)
  have hi (x : ℝ) :
      (∫ φ : ℝ in (0:ℝ)..(2*Real.pi),
        star (chartMode r s k x φ)*(∑ i,c i*chartMode (R i) (S i) (K i) x φ)) =
        ∑ i,c i*(if k=K i then (radialAmp (r+R i) (s+S i) x:ℂ)*d else 0) := by
    have he (φ : ℝ) :
        star (chartMode r s k x φ)*(∑ i,c i*chartMode (R i) (S i) (K i) x φ)=
        ∑ i,c i*(star (chartMode r s k x φ)*chartMode (R i) (S i) (K i) x φ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul,chartAngular_inner]
      rfl
    · intro i hi
      apply Continuous.intervalIntegrable
      exact continuous_const.mul ((continuous_star.comp (chargedB01Mode_angular_continuous _ _ _ _)).mul
        (chargedB01Mode_angular_continuous _ _ _ _))
  unfold chartInner
  simp_rw [hi,Finset.sum_div]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    simp_rw [chartAngular_inner]
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    funext x
    change c i*(if k=K i then (radialAmp (r+R i) (s+S i) x:ℂ)*d else 0)/d =
      c i*((if k=K i then (radialAmp (r+R i) (s+S i) x:ℂ)*d else 0)/d)
    ring
  · intro i hi
    apply Continuous.intervalIntegrable
    by_cases hk : k=K i
    · simp only [hk,if_pos rfl,if_true]
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp
        (chargedB01Radial_continuous _ _)).mul continuous_const)).div_const _
    · simp [hk,continuous_const]

end FQHEResearch
