import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open MvPolynomial
namespace FQHEResearch.JainRowDerivativeLoss

variable {V R : Type*} [DecidableEq V] [CommRing R]

abbrev Poly := MvPolynomial V R

/-- The derivative laws needed to bound the loss in the order of vanishing. -/
structure PartialLaws (D : V → Poly (V:=V) (R:=R) → Poly (V:=V) (R:=R)) : Prop where
  add : ∀ i p q,D i (p+q)=D i p+D i q
  mul : ∀ i p q,D i (p*q)=D i p*q+p*D i q
  c : ∀ i r,D i (MvPolynomial.C r)=0
  x : ∀ i j,D i (MvPolynomial.X j)=if j=i then 1 else 0

variable (D : V → Poly (V:=V) (R:=R) → Poly (V:=V) (R:=R)) (L : PartialLaws D)
include L

theorem derivative_neg (i : V) (P : Poly (V:=V) (R:=R)) : D i (-P)= -D i P := by
  have h := L.add i P (-P)
  rw [add_neg_cancel] at h
  have hz : D i 0=0 := by simpa using L.c i 0
  rw [hz] at h
  linear_combination -h

theorem derivative_sub (i : V) (P Q : Poly (V:=V) (R:=R)) :
    D i (P-Q)=D i P-D i Q := by
  rw [sub_eq_add_neg,L.add,derivative_neg D L,sub_eq_add_neg]

theorem derivative_pow (i : V) (P : Poly (V:=V) (R:=R)) (k : ℕ) :
    D i (P^k)=(k : Poly (V:=V) (R:=R))*P^(k-1)*D i P := by
  induction k with
  | zero =>
    have h : D i 1=0 := by simpa using L.c i 1
    simp [h]
  | succ k ih =>
    rw [pow_succ,L.mul,ih,Nat.cast_succ,Nat.succ_sub_one]
    cases k with
    | zero => simp
    | succ k => simp [pow_succ] <;> ring

/-- Actual shifted electronic row operator Eq9: upper bar-u row
X^{j+1}[(M+1-j)P-X∂P], lower bar-v row X^j[jP+X∂P].
Both are bona fide polynomial operators, with exactly one
partial derivative at this particle. -/
noncomputable def shiftedRowOp (M : R) (j : ℕ) (b : Bool) (i : V)
    (P : Poly (V:=V) (R:=R)) : Poly (V:=V) (R:=R) :=
  if b then (MvPolynomial.X i : Poly (V:=V) (R:=R))^(j+1)*
    (MvPolynomial.C (M+1-(j : R))*P-(MvPolynomial.X i : Poly (V:=V) (R:=R))*D i P)
  else (MvPolynomial.X i : Poly (V:=V) (R:=R))^j*(MvPolynomial.C (j : R)*P+(MvPolynomial.X i : Poly (V:=V) (R:=R))*D i P)

theorem derivative_difference_outside (a b i : V) (ha : i≠a) (hb : i≠b) :
    D i ((MvPolynomial.X b : Poly (V:=V) (R:=R))-MvPolynomial.X a)=0 := by
  rw [derivative_sub D L,L.x,L.x]
  simp [Ne.symm ha,Ne.symm hb]

/-- A derivative outside a chosen difference preserves every
power of that difference; at one endpoint it can lose at most one.
This is the precise no-loss/loss-one mechanism for physical
two-particle coincidence, all powers q. -/
theorem derivative_divisibility_preserve (i : V) (G P : Poly (V:=V) (R:=R))
    (k : ℕ) (hG : D i G=0) (hP : G^k∣P) : G^k∣D i P := by
  obtain ⟨H,rfl⟩ := hP
  rw [L.mul,derivative_pow D L,hG,mul_zero,zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem derivative_divisibility_loss (i : V) (G P : Poly (V:=V) (R:=R))
    (k : ℕ) (hP : G^k∣P) : G^(k-1)∣D i P := by
  obtain ⟨H,rfl⟩ := hP
  cases k with
  | zero => simp
  | succ k =>
    rw [L.mul,derivative_pow D L]
    simp only [Nat.succ_sub_one]
    apply dvd_add
    · refine ⟨(k+1 : Poly (V:=V) (R:=R))*D i G*H,?_⟩
      simp only [Nat.cast_succ]
      ring
    · refine ⟨G*D i H,?_⟩
      rw [pow_succ]
      ring

theorem shiftedRowOp_preserve (M : R) (j : ℕ) (b : Bool) (i : V)
    (G P : Poly (V:=V) (R:=R)) (k : ℕ) (hG : D i G=0) (hP : G^k∣P) :
    G^k∣shiftedRowOp D M j b i P := by
  have hD := derivative_divisibility_preserve D L i G P k hG hP
  unfold shiftedRowOp
  cases b
  · simp only [Bool.false_eq_true,if_false]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hD _)) _
  · simp only [if_pos rfl]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hD _)) _

theorem shiftedRowOp_loss (M : R) (j : ℕ) (b : Bool) (i : V)
    (G P : Poly (V:=V) (R:=R)) (k : ℕ) (hP : G^k∣P) :
    G^(k-1)∣shiftedRowOp D M j b i P := by
  have hD := derivative_divisibility_loss D L i G P k hP
  have hp' : G^(k-1)∣P := by
    apply dvd_trans _ hP
    exact pow_dvd_pow G (Nat.sub_le k 1)
  unfold shiftedRowOp
  cases b
  · simp only [Bool.false_eq_true,if_false]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hp' _) (dvd_mul_of_dvd_right hD _)) _
  · simp only [if_pos rfl]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hp' _) (dvd_mul_of_dvd_right hD _)) _

end FQHEResearch.JainRowDerivativeLoss
