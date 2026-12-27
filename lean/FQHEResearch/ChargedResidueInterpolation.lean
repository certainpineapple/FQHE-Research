import FQHEResearch.ChargedMvEvalFaithful
import FQHEResearch.ChargedResidueOne
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace FQHEResearch
open Polynomial

theorem chargedSymbolic_eval_map {q : ℕ}
    (P : Polynomial (MvPolynomial (Fin q) ℂ)) (z : Fin q→ℂ) (w : ℂ) :
    (P.map (MvPolynomial.eval z)).eval w =
      MvPolynomial.eval z (P.eval (MvPolynomial.C w)) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simp [Polynomial.eval_add,hp,hr]
  | monomial n c => simp


theorem chargedSymbolicPolynomial_zero_of_center_roots {q : ℕ}
    (P : Polynomial (MvPolynomial (Fin q) ℂ)) (S : Finset ℂ)
    (hdeg : P.natDegree<S.card)
    (hroot : ∀ w∈S, P.eval (MvPolynomial.C w)=0) : P=0 := by
  classical
  have hmap (z : Fin q→ℂ) : P.map (MvPolynomial.eval z)=0 := by
    apply chargedPolynomial_eq_zero_of_card_roots _ S
    · exact lt_of_le_of_lt natDegree_map_le hdeg
    · intro w hw
      have he := congrArg (MvPolynomial.eval z) (hroot w hw)
      -- evaluation after mapping coefficients commutes with ring evaluation
      rw [chargedSymbolic_eval_map,hroot w hw,map_zero]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply chargedMv_eval_zero
  intro z
  have he := congrArg (fun p : ℂ[X]=>p.coeff n) (hmap z)
  simpa [Polynomial.coeff_map] using he

theorem chargedSymbolicPolynomial_zero_off_finite {q : ℕ}
    (P : Polynomial (MvPolynomial (Fin q) ℂ)) (S : Finset ℂ)
    (hroot : ∀ w∉S, P.eval (MvPolynomial.C w)=0) : P=0 := by
  classical
  have hmap (z : Fin q→ℂ) : P.map (MvPolynomial.eval z)=0 := by
    apply chargedPolynomial_zero_off_finite _ S
    intro w hw
    have he := congrArg (MvPolynomial.eval z) (hroot w hw)
    rw [chargedSymbolic_eval_map,hroot w hw,map_zero]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply chargedMv_eval_zero
  intro z
  have he := congrArg (fun p : ℂ[X]=>p.coeff n) (hmap z)
  simpa [Polynomial.coeff_map] using he

end FQHEResearch
