import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

noncomputable def chargedPartialZero {q : ℕ} (p : MvPolynomial (Fin (q+1)) ℂ) :
    MvPolynomial (Fin (q+1)) ℂ :=
  (MvPolynomial.finSuccEquiv ℂ q).symm ((MvPolynomial.finSuccEquiv ℂ q p).derivative)

theorem chargedPartialZero_add {q : ℕ} (p r : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartialZero (p+r)=chargedPartialZero p+chargedPartialZero r := by
  simp [chargedPartialZero,Polynomial.derivative_add]

theorem chargedPartialZero_mul {q : ℕ} (p r : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartialZero (p*r)=chargedPartialZero p*r + p*chargedPartialZero r := by
  apply (MvPolynomial.finSuccEquiv ℂ q).injective
  simp [chargedPartialZero,Polynomial.derivative_mul]

theorem chargedPartialZero_C {q : ℕ} (c : ℂ) :
    chargedPartialZero (MvPolynomial.C c : MvPolynomial (Fin (q+1)) ℂ)=0 := by
  have hc : MvPolynomial.finSuccEquiv ℂ q (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    first
    | exact (MvPolynomial.finSuccEquiv ℂ q).commutes c
    | simpa [MvPolynomial.algebraMap_eq,Polynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv ℂ q).commutes c
    | exact DFunLike.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R:=ℂ) (n:=q)) c
  simp [chargedPartialZero,hc]

theorem chargedPartialZero_X_zero {q : ℕ} :
    chargedPartialZero (MvPolynomial.X (0 : Fin (q+1)) : MvPolynomial (Fin (q+1)) ℂ)=1 := by
  simp [chargedPartialZero,MvPolynomial.finSuccEquiv_X_zero]

theorem chargedPartialZero_X_succ {q : ℕ} (j : Fin q) :
    chargedPartialZero (MvPolynomial.X j.succ : MvPolynomial (Fin (q+1)) ℂ)=0 := by
  simp [chargedPartialZero,MvPolynomial.finSuccEquiv_X_succ]

theorem chargedPartialZero_X {q : ℕ} (j : Fin (q+1)) :
    chargedPartialZero (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)=
      if j=0 then 1 else 0 := by
  refine Fin.cases ?_ ?_ j
  · simp [chargedPartialZero_X_zero]
  · intro k
    simp [chargedPartialZero_X_succ,Fin.succ_ne_zero]

theorem chargedRenameSwap_involutive {q : ℕ} (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    rename (Equiv.swap 0 i) (rename (Equiv.swap 0 i) p)=p := by
  rw [rename_rename]
  have he : (Equiv.swap (0 : Fin (q+1)) i) ∘ (Equiv.swap 0 i) = id := by
    funext j
    simp
  rw [he,rename_id]
  rfl

noncomputable def chargedPartial {q : ℕ} (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  rename (Equiv.swap 0 i) (chargedPartialZero (rename (Equiv.swap 0 i) p))

theorem chargedPartial_add {q : ℕ} (i : Fin (q+1)) (p r : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (p+r)=chargedPartial i p+chargedPartial i r := by
  simp [chargedPartial,chargedPartialZero_add]

theorem chargedPartial_mul {q : ℕ} (i : Fin (q+1)) (p r : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (p*r)=chargedPartial i p*r+p*chargedPartial i r := by
  simp only [chargedPartial,map_mul,chargedPartialZero_mul,map_add,chargedRenameSwap_involutive]

theorem chargedPartial_C {q : ℕ} (i : Fin (q+1)) (c : ℂ) :
    chargedPartial i (MvPolynomial.C c : MvPolynomial (Fin (q+1)) ℂ)=0 := by
  simp [chargedPartial,chargedPartialZero_C]

theorem chargedPartial_X {q : ℕ} (i j : Fin (q+1)) :
    chargedPartial i (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)=
      if j=i then 1 else 0 := by
  classical
  have he : (Equiv.swap (0 : Fin (q+1)) i) j=0 ↔ j=i := by
    constructor
    · intro h
      apply (Equiv.swap (0 : Fin (q+1)) i).injective
      simpa using h
    · intro h
      subst j
      simp
  simp [chargedPartial,chargedPartialZero_X,he]

theorem chargedPartial_Xpow {q : ℕ} (i j : Fin (q+1)) (n : ℕ) :
    chargedPartial i ((MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^n) =
      if j=i then (n : MvPolynomial (Fin (q+1)) ℂ)*MvPolynomial.X j^(n-1) else 0 := by
  classical
  induction n with
  | zero =>
    have h1 : chargedPartial i (1 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
      simpa using chargedPartial_C i 1
    simp [h1]
  | succ n ih =>
    rw [pow_succ,chargedPartial_mul,ih,chargedPartial_X]
    by_cases h : j=i
    · simp only [if_pos h,mul_one,Nat.cast_succ,Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => simp [pow_succ]; ring
    · simp [h]

end FQHEResearch
