import FQHEResearch.JainSpherePhysicalRows
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace FQHEResearch
open Polynomial
open JainSpherePhysicalRows

/-- Homogeneous u derivative, on the affine coordinate z=v/u.
M is the holomorphic input degree, before removal of one conjugate. -/
noncomputable def chargedB01AffineU (M : ℂ) (H : ℂ[X]) : ℂ[X] :=
  C M * H - X * H.derivative

noncomputable def chargedB01SpinorA (P m : ℂ) (f g : ℂ[X]) : ℂ[X] :=
  chargedB01AffineU (P+m+1) f + g.derivative

noncomputable def chargedB01SpinorB (f g : ℂ[X]) : ℂ[X] :=
  g-X*f

/-- Projection derivatives hit the entire row product, not only the
Jastrow polynomial or the CF orbital. Exactly Eq. (4)/(5) affine action,
before division by the common spherical denominator. -/
theorem chargedB01SpinorRow_product (P m : ℂ) (f g H : ℂ[X]) :
    chargedB01AffineU (P+m+1) (f*H)+(g*H).derivative =
      chargedB01SpinorA P m f g*H+chargedB01SpinorB f g*H.derivative := by
  simp only [chargedB01AffineU, chargedB01SpinorA, chargedB01SpinorB, derivative_mul]
  ring

theorem chargedB01AffineU_monomial (M : ℂ) (k : ℕ) :
    chargedB01AffineU M (X^k)=C (M-(k:ℂ))*X^k := by
  cases k with
  | zero => simp [chargedB01AffineU]
  | succ k =>
    simp only [chargedB01AffineU,derivative_X_pow,Nat.add_sub_cancel,
      Nat.cast_succ,map_sub,map_add,map_one]
    rw [pow_succ]
    ring

/-- Literal actual (sphere inner-product) orthogonal coefficient for each
allowed output orbital, equal to the affine derivative's coefficient.
No restriction on F or parity; k ranges over degree F+1. -/
theorem chargedB01SphereMonomialCoeff (F k : ℕ) (hk : k≤F+1)
    (upper : Bool) (b : Fin (F+1)) :
    ((F:ℂ)+2) * basisProjectionCoeff F k upper b =
      (if upper then chargedB01AffineU ((F:ℂ)+1) (X^k)
       else derivative (X^k)).coeff b.val := by
  have h := actual_row_all_basis F k hk upper b
  push_cast at h
  rw [h]
  cases upper
  · cases k with
    | zero => simp
    | succ k =>
      simp only [Bool.false_eq_true,if_false,derivative_X_pow,Nat.add_sub_cancel,
        coeff_C_mul, coeff_X_pow]
      by_cases he : b.val=k
      · have he' : b.val+1=k+1 := by omega
        simp [he,he',eq_comm]
      · have he' : b.val+1≠k+1 := by omega
        simp [he,he',eq_comm]
  · simp only [if_pos rfl, if_true]
    rw [chargedB01AffineU_monomial, coeff_C_mul, coeff_X_pow]
    by_cases he : b.val=k
    · simp [he,eq_comm]
    · simp [he,eq_comm]

end FQHEResearch
