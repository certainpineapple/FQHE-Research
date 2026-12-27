import FQHEResearch.ChargedPartialDerivative
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

namespace FQHEResearch.JainActualSpinorGenerators
open FQHEResearch
open MvPolynomial

abbrev P := MvPolynomial (Fin 4) ℂ

noncomputable def u : P := X 0
noncomputable def v : P := X 1
noncomputable def ub : P := X 2
noncomputable def vb : P := X 3

/-- Actual polynomial rows in independent holomorphic and
antiholomorphic spinor coordinates, later restricted to the sphere. -/
noncomputable def A (a b : ℕ) : P := ub*u^a*v^b
noncomputable def B (a b : ℕ) : P := vb*u^a*v^b

/-- Exact infinitesimal spinor generators: the conjugate spinor
carries the contragredient representation, hence the minus signs. -/
noncomputable def raise (f : P) : P :=
  u*chargedPartial 1 f-vb*chargedPartial 2 f

noncomputable def lower (f : P) : P :=
  v*chargedPartial 0 f-ub*chargedPartial 3 f

noncomputable def twiceZ (f : P) : P :=
  u*chargedPartial 0 f-v*chargedPartial 1 f-
    ub*chargedPartial 2 f+vb*chargedPartial 3 f

theorem raise_action_A (a b : ℕ) :
    raise (A a b)=(b:P)*A (a+1) (b-1)-B a b := by
  simp only [raise,lower,twiceZ,A,B,u,v,ub,vb,chargedPartial_mul,chargedPartial_Xpow,chargedPartial_X]
  simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false, if_pos rfl, if_true, zero_mul, mul_zero, add_zero, zero_add]
  simp only [pow_succ] <;> ring

theorem raise_action_B (a b : ℕ) :
    raise (B a b)=(b:P)*B (a+1) (b-1) := by
  simp only [raise,lower,twiceZ,A,B,u,v,ub,vb,chargedPartial_mul,chargedPartial_Xpow,chargedPartial_X]
  simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false, if_pos rfl, if_true, zero_mul, mul_zero, add_zero, zero_add]
  simp only [pow_succ] <;> ring

theorem lower_action_A (a b : ℕ) :
    lower (A a b)=(a:P)*A (a-1) (b+1) := by
  simp only [raise,lower,twiceZ,A,B,u,v,ub,vb,chargedPartial_mul,chargedPartial_Xpow,chargedPartial_X]
  simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false, if_pos rfl, if_true, zero_mul, mul_zero, add_zero, zero_add]
  simp only [pow_succ] <;> ring

theorem lower_action_B (a b : ℕ) :
    lower (B a b)=(a:P)*B (a-1) (b+1)-A a b := by
  simp only [raise,lower,twiceZ,A,B,u,v,ub,vb,chargedPartial_mul,chargedPartial_Xpow,chargedPartial_X]
  simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false, if_pos rfl, if_true, zero_mul, mul_zero, add_zero, zero_add]
  simp only [pow_succ] <;> ring

/-- Twice the actual spinor z-generator, no matrix eigenvalue
is postulated. Both holomorphic and conjugate exponents enter. -/
theorem twiceZ_action_A (a b : ℕ) :
    twiceZ (A a b)=((a:P)-(b:P)-1)*A a b := by
  simp only [raise,lower,twiceZ,A,B,u,v,ub,vb,chargedPartial_mul,chargedPartial_Xpow,chargedPartial_X]
  simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false, if_pos rfl, if_true, zero_mul, mul_zero, add_zero, zero_add]
  cases a <;> cases b <;> simp [Nat.cast_succ,Nat.succ_sub_one,pow_succ] <;> ring

theorem twiceZ_action_B (a b : ℕ) :
    twiceZ (B a b)=((a:P)-(b:P)+1)*B a b := by
  simp only [raise,lower,twiceZ,A,B,u,v,ub,vb,chargedPartial_mul,chargedPartial_Xpow,chargedPartial_X]
  simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false, if_pos rfl, if_true, zero_mul, mul_zero, add_zero, zero_add]
  cases a <;> cases b <;> simp [Nat.cast_succ,Nat.succ_sub_one,pow_succ] <;> ring

theorem lower_sub (f g : P) :
    lower (f-g)=lower f-lower g := by
  unfold lower
  simp only [sub_eq_add_neg,chargedPartial_add]
  have h (i : Fin 4) (p : P) : chargedPartial i (-p) = -chargedPartial i p := by
    have he := chargedPartial_add i p (-p)
    rw [add_neg_cancel] at he
    have hz : chargedPartial i (0:P)=0 := by simpa using chargedPartial_C (q:=3) i 0
    rw [hz] at he
    linear_combination -he
  simp only [h]
  ring

theorem lower_nat_mul (a : ℕ) (f : P) :
    lower ((a:P)*f)=(a:P)*lower f := by
  have hC : (a:P)=MvPolynomial.C (a:ℂ) := by
    simpa using (map_natCast (MvPolynomial.C : ℂ →+* P) a).symm
  rw [hC]
  unfold lower
  simp only [chargedPartial_mul,chargedPartial_C,zero_mul,zero_add]
  ring

/-- Interior block actual derivative composition, using positive
exponents a+1,b+1 to avoid artificial truncated boundary shifts. -/
theorem ladder_action_A_interior (a b : ℕ) :
    lower (raise (A (a+1) b))=
      (((b:P)*((a:P)+2)+1)*A (a+1) b)-
      ((a:P)+1)*B a (b+1) := by
  rw [raise_action_A,lower_sub,lower_nat_mul,lower_action_A,lower_action_B]
  cases b <;> simp [Nat.cast_succ] <;> ring

theorem ladder_action_B_interior (a b : ℕ) :
    lower (raise (B a (b+1)))=
      ((b:P)+1)*((a:P)+1)*B a (b+1)-
      ((b:P)+1)*A (a+1) b := by
  rw [raise_action_B,lower_nat_mul,lower_action_B]
  simp [Nat.cast_succ] <;> ring

end FQHEResearch.JainActualSpinorGenerators
