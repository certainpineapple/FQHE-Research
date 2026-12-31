import FQHEResearch.JainJK02Curve
import FQHEResearch.JainCurveSectionBasis

open Polynomial
namespace FQHEResearch.JainJK02Distinct
open JainJK02Curve JainA02ActualCurve JainA02OriginalEq4
open JainA04Original JainA01CommonZeroLine JainCurveSectionBasis

noncomputable def allDProbe (k p : ℕ) : W k p→ₗ[ℂ]ℂ :=
  (rdLinear (k+1) p (extendWord (fun _ : Fin (k+1)=>true))).comp (W k p).subtype

theorem allDProbe_curve (k p : ℕ) (hp : 0<p) (t : ℂ) :
    allDProbe k p (curveState k p hp t)=
      (-2:ℂ)^(k+1)*(2*((k:ℂ)+3)*t-4) := by
  rw [curveState_value]
  have he : (original_Eq4_equiv k p hp (allDProbe k p)).val=cuspProbe (k+3) := by
    apply section_unique_values
    intro q
    rw [original_Eq4_eval]
    exact hatState_allD k p q hp
  rw [he]
  simp [cuspProbe,Nat.cast_add] <;> ring

/-- The all-R and all-D readouts together exclude any zero vector,
even at t=0. -/
theorem curve_nonzero_all (k p : ℕ) (hp : 0<p) (t : ℂ) :
    curveState k p hp t≠0 := by
  by_cases ht : t=0
  · subst t
    intro hz
    have h := allDProbe_curve k p hp 0
    rw [hz,map_zero] at h
    have hn : (-2:ℂ)^(k+1)≠0 := pow_ne_zero _ (by norm_num)
    have h4 : (2*((k:ℂ)+3)*0-4)≠0 := by simp
    exact (mul_ne_zero hn h4) h.symm
  · exact curveState_ne k p hp ht

/-- Two actual curve states in the indexed interval cannot be
proportional unless their real parameters agree. -/
theorem curve_ray_injective (k p : ℕ) (hp : 0<p) (t u : ℝ)
    (ht : 3≤t) (hu : 3≤u)
    (c : ℂ) (h : curveState k p hp (t:ℂ)=c•curveState k p hp (u:ℂ)) : t=u := by
  have hR := congrArg (rootProbe k p) h
  rw [map_smul,curveState_root,curveState_root,smul_eq_mul] at hR
  have hD := congrArg (allDProbe k p) h
  rw [map_smul,allDProbe_curve,allDProbe_curve,smul_eq_mul] at hD
  have hconst : (-2:ℂ)^(k+1)≠0 := pow_ne_zero _ (by norm_num)
  have hD' : 2*((k:ℂ)+3)*(t:ℂ)-4=c*(2*((k:ℂ)+3)*(u:ℂ)-4) := by
    apply mul_left_cancel₀ hconst
    calc
      _ = c*((-2:ℂ)^(k+1)*(2*((k:ℂ)+3)*(u:ℂ)-4)) := hD
      _ = _ := by ring
  have hz : ((u:ℂ)-(t:ℂ))*(2*((k:ℂ)+3)*(t:ℂ)*(u:ℂ)-4*((t:ℂ)+(u:ℂ)))=0 := by
    linear_combination (u:ℂ)^2*hD' - (2*((k:ℂ)+3)*(u:ℂ)-4)*hR
  have hzR : (u-t)*(2*((k:ℝ)+3)*t*u-4*(t+u))=0 := by exact_mod_cast hz
  have htu1 := mul_nonneg (sub_nonneg.mpr ht) (show 0≤u by linarith)
  have htu2 := mul_nonneg (sub_nonneg.mpr hu) (show 0≤t by linarith)
  have htu3 : 0≤(k:ℝ)*t*u := by positivity
  have hpos : 0<2*((k:ℝ)+3)*t*u-4*(t+u) := by nlinarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzR).resolve_right hpos.ne')).symm

end FQHEResearch.JainJK02Distinct
