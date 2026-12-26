import FQHEResearch.JainSphereAngular
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
open scoped Interval
namespace FQHEResearch.JainSphereChart
open FQHEResearch.JainSphereAngular
open FQHEResearch.JainSphereRadial
open FQHEResearch.JainProjectionWeights

noncomputable def radialAmp (r s : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (1-x))^r*(Real.sqrt x)^s

/-- Actual homogeneous spinor chart: u=sqrt(1-x) real and
v=sqrt(x) exp(iφ), with arbitrary Fourier charge for conjugates. -/
noncomputable def chartMode (r s : ℕ) (k : ℤ) (x φ : ℝ) : ℂ :=
  (radialAmp r s x : ℂ)*angularMode k φ

theorem angularMode_add (k l : ℤ) (φ : ℝ) :
    angularMode (k+l) φ=angularMode k φ*angularMode l φ := by
  unfold angularMode
  rw [← Complex.exp_add]
  congr 1
  simp only [Int.cast_add]
  ring

theorem angularMode_conj (k : ℤ) (φ : ℝ) :
    star (angularMode k φ)=angularMode (-k) φ := by
  unfold angularMode
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp <;> ring

theorem chartMode_mul (r s r' s' : ℕ) (k l : ℤ) (x φ : ℝ) :
    chartMode r s k x φ*chartMode r' s' l x φ=
      chartMode (r+r') (s+s') (k+l) x φ := by
  unfold chartMode radialAmp
  rw [angularMode_add]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  ring

theorem chartMode_conj (r s : ℕ) (k : ℤ) (x φ : ℝ) :
    star (chartMode r s k x φ)=chartMode r s (-k) x φ := by
  unfold chartMode
  rw [star_mul,angularMode_conj]
  simp [mul_comm]

noncomputable def hol (r s : ℕ) (x φ : ℝ) : ℂ := chartMode r s s x φ

theorem hol_mul (r s r' s' : ℕ) (x φ : ℝ) :
    hol r s x φ*hol r' s' x φ=hol (r+r') (s+s') x φ := by
  simp only [hol,chartMode_mul,Int.natCast_add]

/-- The chart monomial is literally the product of coordinate
powers of the two spinor components, not an independently weighted
basis. -/
theorem hol_eq_spinor_powers (r s : ℕ) (x φ : ℝ) :
    hol r s x φ=(hol 1 0 x φ)^r*(hol 0 1 x φ)^s := by
  have hu (m : ℕ) : hol m 0 x φ=(hol 1 0 x φ)^m := by
    induction m with
    | zero => simp [hol,chartMode,radialAmp,angularMode]
    | succ m ih =>
      rw [pow_succ,← ih,hol_mul]
  have hv (m : ℕ) : hol 0 m x φ=(hol 0 1 x φ)^m := by
    induction m with
    | zero => simp [hol,chartMode,radialAmp,angularMode]
    | succ m ih =>
      rw [pow_succ,← ih,hol_mul]
  rw [← hu,← hv,hol_mul,Nat.add_zero,Nat.zero_add]

/-- Actual one-coordinate conjugates as Fourier charge -1 or 0. -/
theorem anti_u (r s : ℕ) (x φ : ℝ) :
    star (hol 1 0 x φ)*hol r s x φ=chartMode (1+r) s s x φ := by
  simp only [hol,chartMode_conj,chartMode_mul,Int.natCast_zero,neg_zero,zero_add,Nat.zero_add]

theorem anti_v (r s : ℕ) (x φ : ℝ) :
    star (hol 0 1 x φ)*hol r s x φ=chartMode r (1+s) ((s : ℤ)-1) x φ := by
  simp only [hol,chartMode_conj,chartMode_mul,Int.natCast_one,Nat.zero_add]
  have he : -(1 : ℤ)+(s : ℤ)=(s : ℤ)-1 := by omega
  rw [he]

/-- Actual angular integration of an arbitrary homogeneous-spinor
overlap at fixed radial coordinate; all off-diagonal terms vanish. -/
theorem chartAngular_inner (r s r' s' : ℕ) (k l : ℤ) (x : ℝ) :
    (∫ φ : ℝ in (0 : ℝ)..(2*Real.pi),
      star (chartMode r s k x φ)*chartMode r' s' l x φ) =
      if k=l then (radialAmp (r+r') (s+s') x : ℂ)*((2*Real.pi : ℝ) : ℂ) else 0 := by
  simp_rw [chartMode_conj,chartMode_mul]
  unfold chartMode
  rw [angular_radial_constant]
  have he : -k+l=0 ↔ k=l := by omega
  simp only [he]

theorem radialAmp_even (r s : ℕ) (x : ℝ) (hx0 : 0≤x) (hx1 : x≤1) :
    radialAmp (r+r) (s+s) x=(1-x)^r*x^s := by
  unfold radialAmp
  rw [← two_mul r,← two_mul s,pow_mul,pow_mul]
  rw [Real.sq_sqrt (by linarith),Real.sq_sqrt hx0]

end FQHEResearch.JainSphereChart
