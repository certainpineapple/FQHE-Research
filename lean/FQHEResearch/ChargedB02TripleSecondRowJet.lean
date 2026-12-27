import FQHEResearch.ChargedB02TripleJetRowProduct

namespace FQHEResearch
open Polynomial

/-- The actual affine differential row of order at most two;
for C=0 this is exactly the previously verified first-order row. -/
noncomputable def chargedSecondRowAt {q : ℕ} (i : Fin (q+1)) (A B C : ℂ[X])
    (H : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  chargedRowAt i A B H+chargedLiftRow i C*chargedPartial i (chargedPartial i H)

theorem chargedSecondRowAt_zero_C {q : ℕ} (i : Fin (q+1)) (A B : ℂ[X])
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedSecondRowAt i A B 0 H=chargedRowAt i A B H := by
  simp [chargedSecondRowAt,chargedLiftRow]

theorem chargedTripleJet_row0 (q : ℕ) (w : ℂ) (b c : ℕ)
    (A B C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 b c (chargedSecondRowAt 0 A B C H)=
      MvPolynomial.C (A.eval w)*chargedTripleJet q w 0 b c H+
      MvPolynomial.C (B.eval w)*chargedTripleJet q w 1 b c H+
      MvPolynomial.C (C.eval w)*chargedTripleJet q w 2 b c H := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedTripleJet_add,
    chargedTripleJet_lift0,chargedTripleJet_partial0] <;> ring

theorem chargedTripleJet_row1 (q : ℕ) (w : ℂ) (a c : ℕ)
    (A B C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a 1 c (chargedSecondRowAt 1 A B C H)=
      MvPolynomial.C (A.derivative.eval w)*chargedTripleJet q w a 0 c H+
      MvPolynomial.C (A.eval w)*chargedTripleJet q w a 1 c H+
      MvPolynomial.C (B.derivative.eval w)*chargedTripleJet q w a 1 c H+
      MvPolynomial.C (B.eval w)*chargedTripleJet q w a 2 c H+
      MvPolynomial.C (C.derivative.eval w)*chargedTripleJet q w a 2 c H+
      MvPolynomial.C (C.eval w)*chargedTripleJet q w a 3 c H := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedTripleJet_add,
    chargedTripleJet_lift1,chargedTripleJet_partial1] <;> ring

theorem chargedTripleJet_row2 (q : ℕ) (w : ℂ) (a b : ℕ)
    (A B C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b 2 (chargedSecondRowAt 2 A B C H)=
      MvPolynomial.C (A.derivative.derivative.eval w)*chargedTripleJet q w a b 0 H+
      MvPolynomial.C (2:ℂ)*MvPolynomial.C (A.derivative.eval w)*chargedTripleJet q w a b 1 H+
      MvPolynomial.C (A.eval w)*chargedTripleJet q w a b 2 H+
      MvPolynomial.C (B.derivative.derivative.eval w)*chargedTripleJet q w a b 1 H+
      MvPolynomial.C (2:ℂ)*MvPolynomial.C (B.derivative.eval w)*chargedTripleJet q w a b 2 H+
      MvPolynomial.C (B.eval w)*chargedTripleJet q w a b 3 H+
      MvPolynomial.C (C.derivative.derivative.eval w)*chargedTripleJet q w a b 2 H+
      MvPolynomial.C (2:ℂ)*MvPolynomial.C (C.derivative.eval w)*chargedTripleJet q w a b 3 H+
      MvPolynomial.C (C.eval w)*chargedTripleJet q w a b 4 H := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedTripleJet_add,
    chargedTripleJet_lift2,chargedTripleJet_partial2] <;> ring

end FQHEResearch
