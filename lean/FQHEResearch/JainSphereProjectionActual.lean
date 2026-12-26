import FQHEResearch.JainSphereChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory
open scoped Interval
namespace FQHEResearch.JainSphereProjectionActual
open FQHEResearch.JainSphereChart
open FQHEResearch.JainSphereAngular
open FQHEResearch.JainSphereRadial
open FQHEResearch.JainProjectionWeights

/-- Normalized sphere area in the actual north-pole LLL chart,
with x=|v|² and azimuth φ. Integration is actual iterated
Lebesgue integration, dφ/(2π) dx. -/
noncomputable def chartInner (f g : ℝ → ℝ → ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1,
    (∫ φ : ℝ in (0 : ℝ)..(2*Real.pi),star (f x φ)*g x φ)/
      ((2*Real.pi : ℝ) : ℂ)

theorem modeInner_offdiag (r s r' s' : ℕ) (k l : ℤ) (h : k≠l) :
    chartInner (chartMode r s k) (chartMode r' s' l)=0 := by
  unfold chartInner
  simp_rw [chartAngular_inner,if_neg h,zero_div]
  simp

/-- Actual diagonal overlap including unequal individual radial
degrees whose two combined radial powers are even. -/
theorem modeInner_diag (r s r' s' m a : ℕ) (k : ℤ)
    (hr : r+r'=m+m) (hs : s+s'=a+a) :
    chartInner (chartMode r s k) (chartMode r' s' k)=
      (sphereNorm m a : ℂ) := by
  unfold chartInner
  simp only [chartAngular_inner,if_pos rfl,hr,hs]
  have hc : ((2*Real.pi : ℝ) : ℂ)≠0 := by
    exact_mod_cast (show (2*Real.pi : ℝ)≠0 by positivity)
  have he (x : ℝ) :
      (radialAmp (m+m) (a+a) x : ℂ)*((2*Real.pi : ℝ) : ℂ)/
          ((2*Real.pi : ℝ) : ℂ)=(radialAmp (m+m) (a+a) x : ℂ) := by
    exact mul_div_cancel_right₀ _ hc
  calc
    _ = ∫ x : ℝ in (0 : ℝ)..1, (radialAmp (m+m) (a+a) x : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact he x
    _ = ∫ x : ℝ in (0 : ℝ)..1, (((1-x)^m*x^a : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ)≤1)] at hx
      change (radialAmp (m+m) (a+a) x : ℂ)=(((1-x)^m*x^a : ℝ) : ℂ)
      rw [radialAmp_even m a x hx.1 hx.2]
    _ = (sphereRadialIntegral m a : ℂ) := by
      unfold sphereRadialIntegral
      rw [intervalIntegral.integral_ofReal]
    _ = _ := by rw [sphereRadial_eq_norm]

/-- Diagonal norm of actual holomorphic monomial on sphere. -/
theorem hol_norm_actual (m a : ℕ) : chartInner (hol m a) (hol m a)=(sphereNorm m a : ℂ) :=
  modeInner_diag m a m a m a a rfl rfl

theorem hol_offdiag_actual (m a m' a' : ℕ) (h : a≠a') :
    chartInner (hol m a) (hol m' a')=0 := by
  apply modeInner_offdiag
  exact_mod_cast h

/-- Actual overlap of one barred-u input with its allowed output
basis monomial. The common input radial powers are exactly those
in the accepted physical norm ratio. -/
theorem anti_u_overlap (m a : ℕ) :
    chartInner (hol m a) (fun x φ => star (hol 1 0 x φ)*hol (m+1) a x φ)=
      (sphereNorm (m+1) a : ℂ) := by
  simp_rw [anti_u]
  change chartInner (chartMode m a a) (chartMode (1+(m+1)) a a)=_
  exact modeInner_diag _ _ _ _ (m+1) a a (by omega) rfl

theorem anti_v_overlap (m a : ℕ) :
    chartInner (hol m a) (fun x φ => star (hol 0 1 x φ)*hol m (a+1) x φ)=
      (sphereNorm m (a+1) : ℂ) := by
  simp_rw [anti_v]
  have hk : ((a+1 : ℕ) : ℤ)-1=(a : ℤ) := by omega
  rw [hk]
  change chartInner (chartMode m a a) (chartMode m (1+(a+1)) a)=_
  exact modeInner_diag _ _ _ _ m (a+1) a rfl (by omega)

theorem anti_u_offdiag (m a r b : ℕ) (h : b≠a) :
    chartInner (hol r b) (fun x φ => star (hol 1 0 x φ)*hol (m+1) a x φ)=0 := by
  simp_rw [anti_u]
  apply modeInner_offdiag
  exact_mod_cast h

theorem anti_v_offdiag (m a r b : ℕ) (h : b≠a) :
    chartInner (hol r b) (fun x φ => star (hol 0 1 x φ)*hol m (a+1) x φ)=0 := by
  simp_rw [anti_v]
  have hk : ((a+1 : ℕ) : ℤ)-1=(a : ℤ) := by omega
  rw [hk]
  apply modeInner_offdiag
  exact_mod_cast h

/-- Actual coefficient of the orthogonal projection onto the
specified (nonzero, mutually orthogonal) homogeneous LLL basis. -/
noncomputable def projectedCoeff (r s : ℕ) (f : ℝ → ℝ → ℂ) : ℂ :=
  chartInner (hol r s) f/chartInner (hol r s) (hol r s)

theorem actual_projection_u (m a : ℕ) :
    projectedCoeff m a (fun x φ => star (hol 1 0 x φ)*hol (m+1) a x φ)=
      (((m : ℝ)+1)/((m : ℝ)+(a : ℝ)+2) : ℝ) := by
  unfold projectedCoeff
  rw [anti_u_overlap,hol_norm_actual]
  rw [← Complex.ofReal_div,sphereNorm_u_ratio]

theorem actual_projection_v (m a : ℕ) :
    projectedCoeff m a (fun x φ => star (hol 0 1 x φ)*hol m (a+1) x φ)=
      (((a : ℝ)+1)/((m : ℝ)+(a : ℝ)+2) : ℝ) := by
  unfold projectedCoeff
  rw [anti_v_overlap,hol_norm_actual]
  rw [← Complex.ofReal_div,sphereNorm_v_ratio]

end FQHEResearch.JainSphereProjectionActual
