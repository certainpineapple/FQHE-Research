import FQHEResearch.StaticD06ReadJets
import FQHEResearch.StaticD05ContactIdentity
import Mathlib.Algebra.Polynomial.Derivative

/-! Taylor coefficients of the actual translated guiding polynomial
in the D.2 polar integral. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four StaticD01 MvPolynomial
noncomputable section

variable (e : Edge) (u : Sample 4)

theorem shift_derivative (f : P 4) :
    Polynomial.derivative (shiftPair e u f) = shiftPair e u (diff e f) := by
  have hx (k : Fin 4) :
      Polynomial.derivative (shiftPair e u (X k)) = shiftPair e u (diff e (X k)) := by
    have hn := distinct e
    rw [shift_X,point,diff_apply]
    split_ifs <;> simp_all [StaticD01.Plane.c,pderiv_X,Pi.single_apply]
  induction f using MvPolynomial.induction_on with
  | C c => simp [shift_C,diff_apply]
  | add _ _ a b => simp only [map_add,a,b]
  | mul_X f k ih =>
    have hd : diff e (f*X k) = diff e f * X k + f * diff e (X k) := by
      simp only [diff_apply,pderiv_mul]
      ring
    rw [map_mul,Polynomial.derivative_mul,ih,hx,hd,map_add,map_mul,map_mul]

def taylor (e : Edge) (a : ℕ) : P 4 →ₗ[ℂ] P 4 :=
  (a.factorial : ℂ)⁻¹ • (diff e ^ a)

theorem shift_taylor (a : ℕ) (f : P 4) :
    (shiftPair e u f).coeff a = Polynomial.C (view e u (taylor e a f)) := by
  induction a generalizing f with
  | zero => simpa [taylor,view] using shift_zero e u f
  | succ a ih =>
    have hd := ih (diff e f)
    rw [← shift_derivative,Polynomial.coeff_derivative] at hd
    have hn : (a:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have hp : (a : Polynomial ℂ)+1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero a
    apply mul_right_cancel₀ hp
    rw [hd,taylor,taylor,LinearMap.smul_apply,LinearMap.smul_apply,pow_succ,
      Module.End.mul_apply,view_scale,view_scale,Nat.factorial_succ]
    rw [← show Polynomial.C ((a:ℂ)+1) = (a:Polynomial ℂ)+1 by simp,← map_mul]
    congr 1
    push_cast
    have hf : (a.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hn,hf]
    ring

theorem taylor_common (a : ℕ) (f : P 4) :
    taylor e a (common e f) = common e (taylor e a f) := by
  have hc : (diff e ^ a) (common e f) = common e ((diff e ^ a) f) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
      exact derive_common e 2 _
  rw [taylor,LinearMap.smul_apply,LinearMap.smul_apply,hc,map_smul]

theorem center_taylor (a : ℕ) (f : P 4) :
    center e (taylor e a f) = (2:ℂ)^a • extract e a f := by
  change mid e (taylor e a f) = _
  rw [taylor,LinearMap.smul_apply,map_smul,extract,LinearMap.smul_apply,
    LinearMap.comp_apply,smul_smul]
  congr 1
  simp [oscillatorWeight,lengthSq,mul_inv,← mul_assoc]

end
end FQHEResearch.StaticD06
