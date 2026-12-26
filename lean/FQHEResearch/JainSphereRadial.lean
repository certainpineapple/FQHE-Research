import FQHEResearch.JainProjectionWeights
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory
open scoped Interval

namespace FQHEResearch.JainSphereRadial

open FQHEResearch.JainProjectionWeights

/-- Actual Lebesgue integral of the squared spinor monomial radial
factor after setting x=|v|², |u|²=1-x. -/
noncomputable def sphereRadialIntegral (m a : ℕ) : ℝ :=
  ∫ x : ℝ in (0 : ℝ)..1, (1-x)^m*x^a

/-- Integration by parts obtains the actual beta-integral recurrence
without assuming the factorial formula. -/
theorem sphereRadial_step (m a : ℕ) :
    ((a : ℝ)+1)*sphereRadialIntegral (m+1) a =
      ((m : ℝ)+1)*sphereRadialIntegral m (a+1) := by
  let u : ℝ → ℝ := fun x => (1-x)^(m+1)
  let v : ℝ → ℝ := fun x => x^(a+1)
  let u' : ℝ → ℝ := fun x => -((m : ℝ)+1)*(1-x)^m
  let v' : ℝ → ℝ := fun x => ((a : ℝ)+1)*x^a
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (m+1))
    convert h using 1 <;> simp [u,u',Nat.cast_succ] <;> ring
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    have h := (hasDerivAt_id x).pow (a+1)
    simpa [v,v',Nat.cast_succ] using h
  have cu : Continuous u := (continuous_const.sub continuous_id).pow _
  have cv : Continuous v := continuous_id.pow _
  have cu' : Continuous u' :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow _)
  have cv' : Continuous v' := continuous_const.mul (continuous_id.pow _)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) cu.continuousOn cv.continuousOn
    (fun x _ => hu x) (fun x _ => hv x)
    (cu'.intervalIntegrable _ _) (cv'.intervalIntegrable _ _)
  have heL : (fun x => u x*v' x) =
      (fun x => ((a : ℝ)+1)*((1-x)^(m+1)*x^a)) := by
    funext x
    simp only [u,v']
    ring
  have heR : (fun x => u' x*v x) =
      (fun x => (-((m : ℝ)+1))*((1-x)^m*x^(a+1))) := by
    funext x
    simp only [u',v]
    ring
  have hzero : v 0 = 0 := by simp [v]
  have hone : u 1 = 0 := by simp [u]
  rw [heL,heR,hone,hzero,zero_mul,mul_zero,sub_self] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa only [sphereRadialIntegral, zero_sub, neg_mul, neg_neg] using h

/-- The factorial normalization satisfies the same recurrence, a
consequence of the accepted monomial norm-ratio lemmas. -/
theorem sphereNorm_step (m a : ℕ) :
    ((a : ℝ)+1)*sphereNorm (m+1) a =
      ((m : ℝ)+1)*sphereNorm m (a+1) := by
  have hd : (m : ℝ)+(a : ℝ)+2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  calc
    _ = ((a : ℝ)+1)*(((m : ℝ)+(a : ℝ)+2)*sphereNorm (m+1) a) := by ring
    _ = ((a : ℝ)+1)*(((m : ℝ)+1)*sphereNorm m a) := by rw [sphereNorm_u_scaled]
    _ = ((m : ℝ)+1)*(((a : ℝ)+1)*sphereNorm m a) := by ring
    _ = ((m : ℝ)+1)*(((m : ℝ)+(a : ℝ)+2)*sphereNorm m (a+1)) := by
      rw [sphereNorm_v_scaled]
    _ = _ := by ring

/-- Exact all-degree beta integral. This connects the already accepted
factorial monomial normalization to the actual radial integral. -/
theorem sphereRadial_eq_norm (m a : ℕ) :
    sphereRadialIntegral m a = sphereNorm m a := by
  induction m generalizing a with
  | zero =>
    simp only [sphereRadialIntegral,pow_zero,one_mul]
    rw [integral_pow]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero a),sub_zero]
    simp only [sphereNorm,Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,
      Nat.factorial_succ a,Nat.cast_mul,Nat.cast_add]
    have hf := factorial_cast_ne a
    have hd : (a : ℝ)+1 ≠ 0 := by positivity
    field_simp [hf,hd]
    <;> ring
  | succ m ih =>
    have h := sphereRadial_step m a
    rw [ih (a+1)] at h
    have hd : (a : ℝ)+1 ≠ 0 := by positivity
    exact mul_left_cancel₀ hd (h.trans (sphereNorm_step m a).symm)

end FQHEResearch.JainSphereRadial
