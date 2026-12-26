import FQHEResearch.ChargedRowCoordinates
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open Polynomial

noncomputable def chargedPhysicalRowA (κ : ℂ) (F G : ℂ[X]) : ℂ[X] :=
  C κ*F-C (1/2)*(G-X*F).derivative

noncomputable def chargedPhysicalRowB (F G : ℂ[X]) : ℂ[X] := G-X*F

noncomputable def chargedPhysicalRowAction (κ : ℂ) (F G H : ℂ[X]) : ℂ[X] :=
  chargedPhysicalRowA κ F G*H + chargedPhysicalRowB F G*H.derivative

theorem chargedPhysicalRow_f_monomial (κ : ℂ) (j k : ℕ) :
    chargedPhysicalRowAction κ (X^j) 0 (X^k) =
    C (κ+((j+1:ℕ):ℂ)/2-(k:ℂ)) * X^(j+k) := by
  simp only [chargedPhysicalRowAction,chargedPhysicalRowA,chargedPhysicalRowB,
    sub_zero,zero_sub,derivative_neg,derivative_mul,derivative_X]
  rw [derivative_pow,derivative_pow]
  -- To avoid natural subtraction in the exponent, separate k=0.
  cases k with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [pow_succ, Nat.cast_succ, div_eq_mul_inv, map_add, map_sub, map_mul]; ring
  | succ k =>
    cases j with
    | zero => simp [pow_succ]; ring
    | succ j => simp [pow_succ, Nat.cast_succ, div_eq_mul_inv, map_add, map_sub, map_mul]; ring

theorem chargedPhysicalRow_g_monomial (κ : ℂ) (j k : ℕ) :
    chargedPhysicalRowAction κ 0 (X^j) (X^k) =
      C ((k:ℂ)-(j:ℂ)/2)*X^(j+k-1) := by
  simp only [chargedPhysicalRowAction,chargedPhysicalRowA,chargedPhysicalRowB,
    mul_zero,sub_zero,zero_sub]
  rw [derivative_pow,derivative_pow]
  cases j with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.cast_succ]
  | succ j =>
    cases k with
    | zero => simp [Nat.cast_succ, div_eq_mul_inv, map_add, map_sub, map_mul]; ring
    | succ k =>
      simp [Nat.cast_succ, pow_succ, div_eq_mul_inv, map_add, map_sub, map_mul]
      ring

end FQHEResearch
