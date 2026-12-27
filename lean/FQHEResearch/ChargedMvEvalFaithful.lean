import FQHEResearch.ChargedPairDiagonal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing

namespace FQHEResearch

theorem chargedMv_eval_split {q : ℕ} (p : MvPolynomial (Fin (q+1)) ℂ)
    (x : ℂ) (z : Fin q→ℂ) :
    MvPolynomial.eval (Fin.cons x z) p =
      Polynomial.eval x ((MvPolynomial.finSuccEquiv ℂ q p).map (MvPolynomial.eval z)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : MvPolynomial.finSuccEquiv ℂ q (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      first
      | exact (MvPolynomial.finSuccEquiv ℂ q).commutes c
      | simpa [MvPolynomial.algebraMap_eq,Polynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv ℂ q).commutes c
      | exact DFunLike.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R:=ℂ) (n:=q)) c
    rw [hc]; simp
  | add p r hp hr =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp =>
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero,hp]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ,hp]

theorem chargedMv_eval_zero {q : ℕ} (p : MvPolynomial (Fin q) ℂ)
    (h : ∀ z : Fin q→ℂ, MvPolynomial.eval z p=0) : p=0 := by
  induction q with
  | zero =>
    have hp : p=MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      clear h
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p r hp hr =>
        rw [map_add,MvPolynomial.C_add,←hp,←hr]
      | mul_X p i hp => exact Fin.elim0 i
    rw [hp,h Fin.elim0,map_zero]
  | succ q ih =>
    let P := MvPolynomial.finSuccEquiv ℂ q p
    have hmap (z : Fin q→ℂ) : P.map (MvPolynomial.eval z)=0 := by
      apply chargedPolynomial_zero_off_finite _ ∅
      intro x hx
      exact (chargedMv_eval_split p x z).symm.trans (h (Fin.cons x z))
    have hP : P=0 := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_zero]
      apply ih
      intro z
      have he := congrArg (fun p : Polynomial ℂ=>p.coeff n) (hmap z)
      simpa [Polynomial.coeff_map] using he
    apply (MvPolynomial.finSuccEquiv ℂ q).injective
    simpa [P] using hP

end FQHEResearch
