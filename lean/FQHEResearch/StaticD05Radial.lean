import FQHEResearch.StaticD05Contact
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Moments of the uniform logarithmic radial variable used in D.2.
The primitive has nonnegative derivative, which supplies integrability
at the singular endpoint as well as the exact integral. -/

namespace FQHEResearch.StaticD05.Four
open Filter MeasureTheory Set StaticD01
open scoped Topology
noncomputable section

def prim : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | n+1 => fun x => x * (-Real.log x)^(n+1) + (n+1 : ℝ)*prim n x

theorem log_power_cont (n : ℕ) :
    ContinuousOn (fun x : ℝ => x * (-Real.log x)^n) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst x
    have ht := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
      (by norm_num : (-1:ℝ) < 0)).tendsto_div_nhds_zero
    have he : Icc (0:ℝ) 1 = insert 0 (Ioc 0 1) := by
      ext x; simp
    rw [he,continuousWithinAt_insert_self,ContinuousWithinAt,zero_mul]
    refine (ht.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.rpow_natCast,abs_of_nonpos (Real.log_nonpos hx.1.le hx.2),
      Real.rpow_neg_one,div_inv_eq_mul,mul_comm]
  · exact (continuousAt_id.mul
      ((Real.continuousAt_log h.ne').neg.pow n)).continuousWithinAt

theorem prim_cont (n : ℕ) : ContinuousOn (prim n) (Icc 0 1) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih => exact (log_power_cont _).add (continuousOn_const.mul ih)

theorem prim_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (prim n) ((-Real.log x)^n) x := by
  induction n with
  | zero => simpa [prim] using hasDerivAt_id' x
  | succ n ih =>
    have h := ((hasDerivAt_id' x).mul (((Real.hasDerivAt_log hx.ne').neg).pow (n+1))).add
      (ih.const_mul (n+1 : ℝ))
    rw [prim]
    convert h using 1
    simp only [Nat.add_sub_cancel,Nat.cast_succ]
    field_simp
    ring

theorem prim_endpoints (n : ℕ) : prim n 1 = n.factorial ∧ prim n 0 = 0 := by
  induction n with
  | zero => simp [prim]
  | succ n h => simp [prim,h.1,h.2,Nat.factorial_succ]

theorem radial_factorial (n : ℕ) :
    ∫ t, (-Real.log t.val)^n ∂uniform = (n.factorial : ℝ) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := prim_deriv n hx.1
  have hp (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      0 ≤ (-Real.log x)^n := pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)) _
  have hi : IntervalIntegrable (fun x => (-Real.log x)^n) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg (prim_cont n) hd hp)
  rw [uniform,integral_subtype_comap measurableSet_Icc (fun x => (-Real.log x)^n),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (prim_cont n) hd hi,
    (prim_endpoints n).1,(prim_endpoints n).2,sub_zero]

end
end FQHEResearch.StaticD05.Four
