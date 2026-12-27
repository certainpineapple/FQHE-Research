import FQHEResearch.ChargedB02QPGroupCore

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Actual cross factor with one common univariate weight, valid also
with zero remaining electrons. For mixed pairs and trimers W carries
different exponents, instead of the old uniform fourth power. -/
noncomputable def chargedQPWeight (q : ℕ) (W : ℂ[X]) : MvPolynomial (Fin q) ℂ :=
  ∏ i : Fin q,W.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem chargedQPWeight_mul (q : ℕ) (P Q : ℂ[X]) :
    chargedQPWeight q (P*Q)=chargedQPWeight q P*chargedQPWeight q Q := by
  classical
  simp only [chargedQPWeight,Polynomial.eval₂_mul,Finset.prod_mul_distrib]

theorem chargedQPWeight_centerPower (q : ℕ) (w : ℂ) (r : ℕ) :
    chargedQPWeight q ((X-C w)^r)=
      ∏ i : Fin q,((MvPolynomial.X i : MvPolynomial (Fin q) ℂ)-MvPolynomial.C w)^r := by
  classical
  simp only [chargedQPWeight,Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]

private theorem chargedQPEval₂_map {q t : ℕ}
    (f : MvPolynomial (Fin q) ℂ→+*MvPolynomial (Fin t) ℂ)
    (hf : ∀ c : ℂ,f (MvPolynomial.C c)=MvPolynomial.C c)
    (W : ℂ[X]) (p : MvPolynomial (Fin q) ℂ) :
    f (W.eval₂ MvPolynomial.C p)=W.eval₂ MvPolynomial.C (f p) := by
  induction W using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [Polynomial.eval₂_add,map_add,hP,hQ]
  | monomial n c => simp only [Polynomial.eval₂_monomial,map_mul,map_pow,hf]

private theorem chargedQPEval₂_C (q : ℕ) (W : ℂ[X]) (w : ℂ) :
    W.eval₂ MvPolynomial.C (MvPolynomial.C w : MvPolynomial (Fin q) ℂ)=
      MvPolynomial.C (W.eval w) := by
  induction W using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [Polynomial.eval₂_add,Polynomial.eval_add,map_add,hP,hQ]
  | monomial n c => simp only [Polynomial.eval₂_monomial,Polynomial.eval_monomial,map_mul,map_pow]

/-- Specializing the pair evaluates W twice and leaves the same W
on every remaining actual polynomial coordinate. -/
theorem chargedQPWeight_pairSpecialize (q : ℕ) (W : ℂ[X]) (w : ℂ) :
    chargedPairSpecialize q w (chargedQPWeight (q+2) W)=
      MvPolynomial.C ((W.eval w)^2)*chargedQPWeight q W := by
  classical
  simp only [chargedQPWeight,map_prod,
    chargedQPEval₂_map (chargedPairSpecialize q w) (chargedPairSpecialize_C q w)]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [chargedPairSpecialize_X_zero,Fin.succ_zero_eq_one,
    chargedPairSpecialize_X_one,chargedPairSpecialize_X_tail,chargedQPEval₂_C,map_pow]
  ring

theorem chargedQPWeight_tripleSpecialize (q : ℕ) (W : ℂ[X]) (w : ℂ) :
    chargedTripleSpecialize q w (chargedQPWeight (q+3) W)=
      MvPolynomial.C ((W.eval w)^3)*chargedQPWeight q W := by
  classical
  simp only [chargedQPWeight,map_prod,
    chargedQPEval₂_map (chargedTripleSpecialize q w) (chargedTripleSpecialize_C q w)]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  have h2 : (1 : Fin (q+2)).succ=(2 : Fin (q+3)) := by apply Fin.ext; rfl
  simp only [chargedTripleSpecialize_X0,Fin.succ_zero_eq_one,h2,
    chargedTripleSpecialize_X1,chargedTripleSpecialize_X2,chargedTripleSpecialize_Xtail,chargedQPEval₂_C,map_pow]
  ring

/-- Original cross exponent four for a pair, with arbitrary prior
mixed-group weights and without assuming any root multiplicities. -/
theorem chargedQPWeight_pairFactor (q : ℕ) (W : ℂ[X]) (w : ℂ) :
    chargedPairSpecialize q w
      (chargedQPWeight (q+2) W*chargedPairSpectatorFactor q)=
      MvPolynomial.C ((W.eval w)^2)*
        (chargedQPWeight q (W*(X-C w)^4)*(chargedVandermonde : MvPolynomial (Fin q) ℂ)^2) := by
  rw [map_mul,chargedQPWeight_pairSpecialize,chargedPairSpecialize_spectator,
    chargedQPWeight_mul,chargedQPWeight_centerPower]
  ring

/-- Original cross exponent six for a triple, with arbitrary prior W. -/
theorem chargedQPWeight_tripleFactor (q : ℕ) (W : ℂ[X]) (w : ℂ) :
    chargedTripleSpecialize q w
      (chargedQPWeight (q+3) W*chargedTripleSpectatorFactor q)=
      MvPolynomial.C ((W.eval w)^3)*
        (chargedQPWeight q (W*(X-C w)^6)*(chargedVandermonde : MvPolynomial (Fin q) ℂ)^2) := by
  rw [map_mul,chargedQPWeight_tripleSpecialize,chargedTripleSpecialize_spectator,
    chargedQPWeight_mul,chargedQPWeight_centerPower]
  ring

end FQHEResearch
