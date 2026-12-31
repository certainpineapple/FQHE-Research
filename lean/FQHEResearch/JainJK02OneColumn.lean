import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic

open Polynomial
namespace FQHEResearch.JainJK02OneColumn

/-- First marker coefficient of the exact local A+B∂ readout.
The derivative acts on f, not on A or B. At marker exponent one
the factorial is exactly 1. -/
theorem first_marker_coeff (z a b : ℂ) (f : ℂ[X]) :
    (((C a*X+C b)*(f.comp (X+C z))).coeff 1)=
      a*f.eval z+b*f.derivative.eval z := by
  let T := f.comp (X+C z)
  have h0 : T.coeff 0=f.eval z := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [T,eval_comp]
  have h1 : T.coeff 1=f.derivative.eval z := by
    have hh : T.derivative.coeff 0=T.coeff 1 := by simp [coeff_derivative]
    rw [← hh,Polynomial.coeff_zero_eq_eval_zero]
    simp [T,derivative_comp,eval_comp]
  change ((C a*X+C b)*T).coeff 1=_
  rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul,h0,h1]

end FQHEResearch.JainJK02OneColumn
