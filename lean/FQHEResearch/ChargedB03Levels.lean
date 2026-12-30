import FQHEResearch.ChargedB03Ordinary

/-! Pure orbital levels, including their arbitrary superpositions.
The lower level consists of multiplication operators. The upper
level consists of B∂ − D/(m+2)·B′. Both conditions are invariant. -/

namespace FQHEResearch.SingleHole
open Exciton JainA05LocalRows Polynomial
open SingleQP hiding Row

variable {D m : ℕ} {r : Row}

def InLevel (s : ℂ) (lower : Bool) (r : Row) : Prop :=
  if lower then r.2 = 0 else r.1 = (-s) • derivative r.2

theorem slope_eq (D m : ℕ) : slope D m * ((m:ℂ)+2) = D := by
  have h : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : m+2 ≠ 0)
  exact div_mul_cancel₀ _ h

theorem upper_down (D m : ℕ) (f : ℂ[X]) :
    orbit .down m ((-slope D m) • derivative f) - C (D:ℂ) * f =
      (-slope D m) • derivative (orbit .down (m+2) f) := by
  have hs := congrArg (C : ℂ →+* ℂ[X]) (slope_eq D m)
  rw [map_mul,map_add,map_ofNat] at hs
  simp only [orbit,Polynomial.smul_eq_C_mul,derivative_C_mul,derivative_mul,
    derivative_X_pow,derivative_X,map_sub,Nat.cast_add,Nat.cast_ofNat,map_neg,map_add,
    map_ofNat,Nat.reduceSub,pow_one]
  rw [← hs]
  simp
  ring

theorem InLevel.rotate {b : Bool} (h : InLevel (slope D m) b r) (u : Axis) :
    InLevel (slope D m) b (rotateLow u D m r) := by
  cases b with
  | true =>
    change r.2 = 0 at h
    cases u <;> simp [InLevel,rotateLow,SingleQP.rotate,lift,h,orbit]
  | false =>
    simp only [InLevel,Bool.false_eq_true,if_false] at h
    cases u with
    | up => simp [InLevel,rotateLow,SingleQP.rotate,lift,h]
    | down =>
      simpa only [InLevel,Bool.false_eq_true,if_false,rotateLow,SingleQP.rotate,lift,h,
        mul_zero,sub_zero] using upper_down D m r.2

theorem lower_vanish {s : ℂ} (h : InLevel s false r) (j : ℕ) :
    lowerCoord s j r = 0 := by
  simp only [InLevel,Bool.false_eq_true,if_false] at h
  simp [lowerCoord,h]

theorem upper_vanish {s : ℂ} (h : InLevel s true r) (j : ℕ) :
    upperCoord j r = 0 := by
  change r.2 = 0 at h
  simp [upperCoord,h]

end FQHEResearch.SingleHole
