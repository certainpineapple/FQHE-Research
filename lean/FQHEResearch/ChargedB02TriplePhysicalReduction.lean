import FQHEResearch.ChargedB02TripleSecondRowJet
import FQHEResearch.ChargedB02TripleDeltaSqJets

namespace FQHEResearch
open Polynomial

theorem chargedTripleJet_sub (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H K : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (H-K)=chargedTripleJet q w a b c H-chargedTripleJet q w a b c K := by
  apply eq_sub_of_add_eq
  rw [←chargedTripleJet_add,sub_add_cancel]

private theorem chargedTripleOrdered_012 (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 1 2 (chargedSecondRowAt 0 (A 0) (B 0) 0 (chargedSecondRowAt 1 (A 1) (B 1) 0 (chargedSecondRowAt 2 (A 2) (B 2) C (((chargedTripleLocalDelta q)^2*H))))) =
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((A 0).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-48:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((A 1).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 2).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (-96:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (96:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 1 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.derivative.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-48:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).derivative.eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 0 H := by
  simp only [chargedTripleJet_row0,chargedTripleJet_row1,chargedTripleJet_row2,
    chargedTripleJet_Cmul,chargedTripleJet_add,derivative_zero,eval_zero,map_zero,
    zero_mul,mul_zero,zero_add,add_zero]
  simp (disch := decide) only [chargedTripleJet_deltaSq_zero_lt6,
    chargedTripleJet_deltaSq_024,chargedTripleJet_deltaSq_033,chargedTripleJet_deltaSq_114,
    chargedTripleJet_deltaSq_132,chargedTripleJet_deltaSq_213,chargedTripleJet_deltaSq_222,
    chargedTripleJet_deltaSq_123,chargedTripleJet_deltaSq_223,chargedTripleJet_deltaSq_133,
    chargedTripleJet_deltaSq_124,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_neg,map_ofNat]
  ring

private theorem chargedTripleOrdered_021 (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 1 2 (chargedSecondRowAt 0 (A 0) (B 0) 0 (chargedSecondRowAt 1 (A 2) (B 2) C (chargedSecondRowAt 2 (A 1) (B 1) 0 (((chargedTripleLocalDelta q)^2*H))))) =
      MvPolynomial.C (-72:ℂ)*MvPolynomial.C ((A 0).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 2).eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((A 1).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-72:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (72:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (72:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 1 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).derivative.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.derivative.eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 0 H := by
  simp only [chargedTripleJet_row0,chargedTripleJet_row1,chargedTripleJet_row2,
    chargedTripleJet_Cmul,chargedTripleJet_add,derivative_zero,eval_zero,map_zero,
    zero_mul,mul_zero,zero_add,add_zero]
  simp (disch := decide) only [chargedTripleJet_deltaSq_zero_lt6,
    chargedTripleJet_deltaSq_024,chargedTripleJet_deltaSq_033,chargedTripleJet_deltaSq_114,
    chargedTripleJet_deltaSq_132,chargedTripleJet_deltaSq_213,chargedTripleJet_deltaSq_222,
    chargedTripleJet_deltaSq_123,chargedTripleJet_deltaSq_223,chargedTripleJet_deltaSq_133,
    chargedTripleJet_deltaSq_124,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_neg,map_ofNat]
  ring

private theorem chargedTripleOrdered_102 (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 1 2 (chargedSecondRowAt 0 (A 1) (B 1) 0 (chargedSecondRowAt 1 (A 0) (B 0) 0 (chargedSecondRowAt 2 (A 2) (B 2) C (((chargedTripleLocalDelta q)^2*H))))) =
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((A 1).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-48:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((A 0).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 2).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (-96:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (96:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 1 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C (C.derivative.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-48:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).derivative.eval w)*MvPolynomial.C (C.eval w)*chargedTripleJet q w 0 0 0 H := by
  simp only [chargedTripleJet_row0,chargedTripleJet_row1,chargedTripleJet_row2,
    chargedTripleJet_Cmul,chargedTripleJet_add,derivative_zero,eval_zero,map_zero,
    zero_mul,mul_zero,zero_add,add_zero]
  simp (disch := decide) only [chargedTripleJet_deltaSq_zero_lt6,
    chargedTripleJet_deltaSq_024,chargedTripleJet_deltaSq_033,chargedTripleJet_deltaSq_114,
    chargedTripleJet_deltaSq_132,chargedTripleJet_deltaSq_213,chargedTripleJet_deltaSq_222,
    chargedTripleJet_deltaSq_123,chargedTripleJet_deltaSq_223,chargedTripleJet_deltaSq_133,
    chargedTripleJet_deltaSq_124,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_neg,map_ofNat]
  ring

private theorem chargedTripleOrdered_120 (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 1 2 (chargedSecondRowAt 0 (A 1) (B 1) 0 (chargedSecondRowAt 1 (A 2) (B 2) C (chargedSecondRowAt 2 (A 0) (B 0) 0 (((chargedTripleLocalDelta q)^2*H))))) =
      MvPolynomial.C (-72:ℂ)*MvPolynomial.C ((A 1).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 2).eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((A 0).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-72:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (72:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (72:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 1 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).derivative.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C (C.derivative.eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 0 H := by
  simp only [chargedTripleJet_row0,chargedTripleJet_row1,chargedTripleJet_row2,
    chargedTripleJet_Cmul,chargedTripleJet_add,derivative_zero,eval_zero,map_zero,
    zero_mul,mul_zero,zero_add,add_zero]
  simp (disch := decide) only [chargedTripleJet_deltaSq_zero_lt6,
    chargedTripleJet_deltaSq_024,chargedTripleJet_deltaSq_033,chargedTripleJet_deltaSq_114,
    chargedTripleJet_deltaSq_132,chargedTripleJet_deltaSq_213,chargedTripleJet_deltaSq_222,
    chargedTripleJet_deltaSq_123,chargedTripleJet_deltaSq_223,chargedTripleJet_deltaSq_133,
    chargedTripleJet_deltaSq_124,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_neg,map_ofNat]
  ring

private theorem chargedTripleOrdered_201 (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 1 2 (chargedSecondRowAt 0 (A 2) (B 2) C (chargedSecondRowAt 1 (A 0) (B 0) 0 (chargedSecondRowAt 2 (A 1) (B 1) 0 (((chargedTripleLocalDelta q)^2*H))))) =
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 2).eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((A 0).eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-48:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((A 1).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (-144:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 1 H+
      MvPolynomial.C (-96:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).eval w)*MvPolynomial.C ((B 1).derivative.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 0).derivative.eval w)*MvPolynomial.C ((B 1).eval w)*chargedTripleJet q w 0 0 0 H := by
  simp only [chargedTripleJet_row0,chargedTripleJet_row1,chargedTripleJet_row2,
    chargedTripleJet_Cmul,chargedTripleJet_add,derivative_zero,eval_zero,map_zero,
    zero_mul,mul_zero,zero_add,add_zero]
  simp (disch := decide) only [chargedTripleJet_deltaSq_zero_lt6,
    chargedTripleJet_deltaSq_024,chargedTripleJet_deltaSq_033,chargedTripleJet_deltaSq_114,
    chargedTripleJet_deltaSq_132,chargedTripleJet_deltaSq_213,chargedTripleJet_deltaSq_222,
    chargedTripleJet_deltaSq_123,chargedTripleJet_deltaSq_223,chargedTripleJet_deltaSq_133,
    chargedTripleJet_deltaSq_124,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_neg,map_ofNat]
  ring

private theorem chargedTripleOrdered_210 (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 1 2 (chargedSecondRowAt 0 (A 2) (B 2) C (chargedSecondRowAt 1 (A 1) (B 1) 0 (chargedSecondRowAt 2 (A 0) (B 0) 0 (((chargedTripleLocalDelta q)^2*H))))) =
      MvPolynomial.C (24:ℂ)*MvPolynomial.C ((B 2).eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((A 1).eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (-48:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((A 0).eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (48:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (-144:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 1 H+
      MvPolynomial.C (-96:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).eval w)*MvPolynomial.C ((B 0).derivative.eval w)*chargedTripleJet q w 0 0 0 H+
      MvPolynomial.C (24:ℂ)*MvPolynomial.C (C.eval w)*MvPolynomial.C ((B 1).derivative.eval w)*MvPolynomial.C ((B 0).eval w)*chargedTripleJet q w 0 0 0 H := by
  simp only [chargedTripleJet_row0,chargedTripleJet_row1,chargedTripleJet_row2,
    chargedTripleJet_Cmul,chargedTripleJet_add,derivative_zero,eval_zero,map_zero,
    zero_mul,mul_zero,zero_add,add_zero]
  simp (disch := decide) only [chargedTripleJet_deltaSq_zero_lt6,
    chargedTripleJet_deltaSq_024,chargedTripleJet_deltaSq_033,chargedTripleJet_deltaSq_114,
    chargedTripleJet_deltaSq_132,chargedTripleJet_deltaSq_213,chargedTripleJet_deltaSq_222,
    chargedTripleJet_deltaSq_123,chargedTripleJet_deltaSq_223,chargedTripleJet_deltaSq_133,
    chargedTripleJet_deltaSq_124,mul_zero,zero_mul,zero_add,add_zero,map_mul,map_neg,map_ofNat]
  ring

/-- Actual six signed row assignments: the first two rows are
first-order and the third has arbitrary second derivative coefficient C.
They act on the literal local Δ3² times an arbitrary polynomial H
retaining every outside electron. -/
noncomputable def chargedTriplePhysicalAlternating (q : ℕ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    MvPolynomial (Fin (q+3)) ℂ :=
  chargedSecondRowAt 0 (A 0) (B 0) 0 (chargedSecondRowAt 1 (A 1) (B 1) 0 (chargedSecondRowAt 2 (A 2) (B 2) C (((chargedTripleLocalDelta q)^2*H)))) -
  chargedSecondRowAt 0 (A 0) (B 0) 0 (chargedSecondRowAt 1 (A 2) (B 2) C (chargedSecondRowAt 2 (A 1) (B 1) 0 (((chargedTripleLocalDelta q)^2*H)))) -
  chargedSecondRowAt 0 (A 1) (B 1) 0 (chargedSecondRowAt 1 (A 0) (B 0) 0 (chargedSecondRowAt 2 (A 2) (B 2) C (((chargedTripleLocalDelta q)^2*H)))) +
  chargedSecondRowAt 0 (A 1) (B 1) 0 (chargedSecondRowAt 1 (A 2) (B 2) C (chargedSecondRowAt 2 (A 0) (B 0) 0 (((chargedTripleLocalDelta q)^2*H)))) +
  chargedSecondRowAt 0 (A 2) (B 2) C (chargedSecondRowAt 1 (A 0) (B 0) 0 (chargedSecondRowAt 2 (A 1) (B 1) 0 (((chargedTripleLocalDelta q)^2*H)))) -
  chargedSecondRowAt 0 (A 2) (B 2) C (chargedSecondRowAt 1 (A 1) (B 1) 0 (chargedSecondRowAt 2 (A 0) (B 0) 0 (((chargedTripleLocalDelta q)^2*H))))

/-- Literal original Eq7 trimer identity with arbitrary row
polynomials and arbitrary symbolic spectator. No assumption on H's
derivatives: all three order-seven jet contributions cancel in the
alternating sum. -/
theorem chargedTriplePhysical_reduction (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (chargedTriplePhysicalAlternating q A B C H)=
      MvPolynomial.C (132*
        (((A 0).eval w+(9/11:ℂ)*(B 0).derivative.eval w)*(B 1).eval w-
         ((A 1).eval w+(9/11:ℂ)*(B 1).derivative.eval w)*(B 0).eval w)*
        C.eval w)*chargedTripleSpecialize q w H := by
  let T : ℂ := 132*
        (((A 0).eval w+(9/11:ℂ)*(B 0).derivative.eval w)*(B 1).eval w-
         ((A 1).eval w+(9/11:ℂ)*(B 1).derivative.eval w)*(B 0).eval w)*
        C.eval w
  change chargedTripleExtract q w (chargedTriplePhysicalAlternating q A B C H)=
    MvPolynomial.C T*chargedTripleSpecialize q w H
  rw [chargedTripleExtract_eq_jet]
  have ht : 2*T=264*((A 0).eval w*(B 1).eval w-(A 1).eval w*(B 0).eval w)*C.eval w+
      216*((B 0).derivative.eval w*(B 1).eval w-(B 1).derivative.eval w*(B 0).eval w)*C.eval w := by
    dsimp only [T]
    ring
  have hz : chargedTripleJet q w 0 0 0 H=chargedTripleSpecialize q w H := rfl
  have hj : chargedTripleJet q w 0 1 2 (chargedTriplePhysicalAlternating q A B C H)=
      MvPolynomial.C (2*T)*chargedTripleSpecialize q w H := by
    rw [ht]
    simp only [chargedTriplePhysicalAlternating,chargedTripleJet_add,chargedTripleJet_sub,
      chargedTripleOrdered_012,chargedTripleOrdered_021,chargedTripleOrdered_102,
      chargedTripleOrdered_120,chargedTripleOrdered_201,chargedTripleOrdered_210,
      hz,map_add,map_sub,map_mul,map_neg,map_ofNat]
    ring
  rw [hj,←mul_assoc,←map_mul]
  have he : (1/2:ℂ)*(2*T)=T := by ring
  rw [he]

end FQHEResearch
