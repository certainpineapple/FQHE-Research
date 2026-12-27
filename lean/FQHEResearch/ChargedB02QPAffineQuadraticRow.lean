import FQHEResearch.ChargedB02QPHighestC
import FQHEResearch.ChargedB02QPSphereQuadraticProjection

namespace FQHEResearch
open Polynomial

/-- Affine operators obtained from homogeneous derivatives of u^M H(v/u).
U lowers the homogeneous degree by one; V is the affine derivative. -/
noncomputable def chargedQPAffineU (M : ℂ) (H : ℂ[X]) : ℂ[X] :=
  C M*H-X*H.derivative

noncomputable def chargedQPAffineUU (M : ℂ) (H : ℂ[X]) : ℂ[X] :=
  chargedQPAffineU (M-1) (chargedQPAffineU M H)

noncomputable def chargedQPAffineUV (M : ℂ) (H : ℂ[X]) : ℂ[X] :=
  chargedQPAffineU (M-1) H.derivative

noncomputable def chargedQPAffineVV (H : ℂ[X]) : ℂ[X] :=
  H.derivative.derivative

theorem chargedQPAffineUU_expand (M : ℂ) (H : ℂ[X]) :
    chargedQPAffineUU M H=
      C (M*(M-1))*H-C (2*(M-1))*X*H.derivative+X^2*H.derivative.derivative := by
  simp only [chargedQPAffineUU,chargedQPAffineU,derivative_sub,derivative_C_mul,
    derivative_mul,derivative_C,derivative_X,map_mul,map_sub,map_one,map_ofNat]
  ring

theorem chargedQPAffineUV_expand (M : ℂ) (H : ℂ[X]) :
    chargedQPAffineUV M H=C (M-1)*H.derivative-X*H.derivative.derivative := rfl

/-- Exact lower coefficients of a genuine second-order projected row;
the common nonzero sphere denominator is removed. -/
noncomputable def chargedQPSecondPhysicalA (M : ℂ) (F0 F1 F2 : ℂ[X]) : ℂ[X] :=
  C (M*(M-1))*F0-C (2*(M-1))*X*F0.derivative+X^2*F0.derivative.derivative+
    C (M-1)*F1.derivative-X*F1.derivative.derivative+F2.derivative.derivative

noncomputable def chargedQPSecondPhysicalB (M : ℂ) (F0 F1 F2 : ℂ[X]) : ℂ[X] :=
  -C (2*(M-1))*X*F0+C 2*X^2*F0.derivative+
    C (M-1)*F1-C 2*X*F1.derivative+C 2*F2.derivative

/-- Literal second-order physical affine row after the two homogeneous
derivatives act on their full row products. The highest coefficient
is the already verified original z²F0−zF1+F2. -/
theorem chargedQPSecondPhysicalRow_expand (M : ℂ) (F0 F1 F2 H : ℂ[X]) :
    chargedQPAffineUU M (F0*H)+chargedQPAffineUV M (F1*H)+chargedQPAffineVV (F2*H)=
      chargedQPSecondPhysicalA M F0 F1 F2*H+
      chargedQPSecondPhysicalB M F0 F1 F2*H.derivative+
      chargedB02HighestC F0 F1 F2*H.derivative.derivative := by
  simp only [chargedQPAffineUU_expand,chargedQPAffineUV_expand,chargedQPAffineVV,
    chargedQPSecondPhysicalA,chargedQPSecondPhysicalB,chargedB02HighestC,
    derivative_mul,derivative_add,map_mul,map_sub,map_one,map_ofNat]
  ring

theorem chargedQPAffineU_Cmul (M z : ℂ) (H : ℂ[X]) :
    chargedQPAffineU M (C z*H)=C z*chargedQPAffineU M H := by
  simp only [chargedQPAffineU,derivative_C_mul]
  ring

theorem chargedQPAffineU_monomial (M : ℂ) (k : ℕ) :
    chargedQPAffineU M (X^k)=C (M-(k:ℂ))*X^k := by
  cases k with
  | zero => simp [chargedQPAffineU]
  | succ k =>
    simp only [chargedQPAffineU,derivative_X_pow,Nat.add_sub_cancel,Nat.cast_succ,map_sub,map_add,map_one]
    rw [pow_succ]
    ring

theorem chargedQPAffineUU_monomial (M : ℂ) (k : ℕ) :
    chargedQPAffineUU M (X^k)=C ((M-(k:ℂ))*(M-(k:ℂ)-1))*X^k := by
  rw [chargedQPAffineUU,chargedQPAffineU_monomial,chargedQPAffineU_Cmul,
    chargedQPAffineU_monomial,map_mul]
  simp only [map_sub,map_one]
  ring

theorem chargedQPAffineUV_monomial (M : ℂ) (k : ℕ) :
    chargedQPAffineUV M (X^k)=C ((k:ℂ)*(M-(k:ℂ)))*X^(k-1) := by
  cases k with
  | zero => simp [chargedQPAffineUV,chargedQPAffineU]
  | succ k =>
    simp only [chargedQPAffineUV,derivative_X_pow,Nat.add_sub_cancel]
    rw [chargedQPAffineU_Cmul,chargedQPAffineU_monomial,map_mul]
    simp only [Nat.cast_succ,map_sub,map_add,map_one]
    ring

theorem chargedQPAffineVV_monomial (k : ℕ) :
    chargedQPAffineVV (X^k)=C ((k:ℂ)*((k:ℂ)-1))*X^(k-2) := by
  cases k with
  | zero => simp [chargedQPAffineVV]
  | succ k =>
    cases k with
    | zero => simp [chargedQPAffineVV]
    | succ k =>
      unfold chargedQPAffineVV
      rw [derivative_X_pow,show k+1+1-1=k+1 by omega,derivative_C_mul,
        derivative_X_pow,show k+1-1=k by omega,show k+1+1-2=k by omega]
      simp only [Nat.cast_succ,map_mul,map_sub,map_add,map_one]
      ring

end FQHEResearch
