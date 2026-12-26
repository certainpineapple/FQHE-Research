import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Complex.Basic

namespace FQHEResearch

theorem finiteMvPolynomial_noZeroDivisors (R : Type*) [CommRing R] [NoZeroDivisors R] [Nontrivial R] (q : ℕ) :
    NoZeroDivisors (MvPolynomial (Fin q) R) := by
  induction q with
  | zero =>
    have hrep (p : MvPolynomial (Fin 0) R) :
        p=MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p r hp hr =>
        rw [map_add,MvPolynomial.C_add,←hp,←hr]
      | mul_X p i hp => exact Fin.elim0 i
    constructor
    intro p r h
    have hz : MvPolynomial.eval Fin.elim0 p * MvPolynomial.eval Fin.elim0 r=0 := by
      simpa only [map_mul,map_zero] using congrArg (MvPolynomial.eval Fin.elim0) h
    rcases mul_eq_zero.mp hz with hp|hr
    · left
      rw [hrep p,hp,map_zero]
    · right
      rw [hrep r,hr,map_zero]
  | succ q ih =>
    letI : NoZeroDivisors (MvPolynomial (Fin q) R) := ih
    constructor
    intro p r h
    have hz := congrArg (MvPolynomial.finSuccEquiv R q) h
    simp only [map_mul,map_zero] at hz
    rcases mul_eq_zero.mp hz with hp|hr
    · left
      apply (MvPolynomial.finSuccEquiv R q).injective
      simpa using hp
    · right
      apply (MvPolynomial.finSuccEquiv R q).injective
      simpa using hr

end FQHEResearch
