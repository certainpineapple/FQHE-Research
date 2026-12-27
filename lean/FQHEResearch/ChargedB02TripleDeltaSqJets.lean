import FQHEResearch.ChargedB02TripleJetPower
import FQHEResearch.ChargedB02TripleExtractSpectator
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

/-- The same exact 19 coefficients as the already audited Δ3²
expansion, expressed at arbitrary center w with all other variables
retained. The identity is literally on the actual polynomial. -/
theorem chargedTripleLocalDeltaSq_centered (q : ℕ) (w : ℂ) :
    (chargedTripleLocalDelta q)^2 =
      MvPolynomial.C (1:ℂ)*chargedTripleCenteredMonomial q w 4 2 0
      + MvPolynomial.C (-2:ℂ)*chargedTripleCenteredMonomial q w 4 1 1
      + MvPolynomial.C (1:ℂ)*chargedTripleCenteredMonomial q w 4 0 2
      + MvPolynomial.C (-2:ℂ)*chargedTripleCenteredMonomial q w 3 3 0
      + MvPolynomial.C (2:ℂ)*chargedTripleCenteredMonomial q w 3 2 1
      + MvPolynomial.C (2:ℂ)*chargedTripleCenteredMonomial q w 3 1 2
      + MvPolynomial.C (-2:ℂ)*chargedTripleCenteredMonomial q w 3 0 3
      + MvPolynomial.C (1:ℂ)*chargedTripleCenteredMonomial q w 2 4 0
      + MvPolynomial.C (2:ℂ)*chargedTripleCenteredMonomial q w 2 3 1
      + MvPolynomial.C (-6:ℂ)*chargedTripleCenteredMonomial q w 2 2 2
      + MvPolynomial.C (2:ℂ)*chargedTripleCenteredMonomial q w 2 1 3
      + MvPolynomial.C (1:ℂ)*chargedTripleCenteredMonomial q w 2 0 4
      + MvPolynomial.C (-2:ℂ)*chargedTripleCenteredMonomial q w 1 4 1
      + MvPolynomial.C (2:ℂ)*chargedTripleCenteredMonomial q w 1 3 2
      + MvPolynomial.C (2:ℂ)*chargedTripleCenteredMonomial q w 1 2 3
      + MvPolynomial.C (-2:ℂ)*chargedTripleCenteredMonomial q w 1 1 4
      + MvPolynomial.C (1:ℂ)*chargedTripleCenteredMonomial q w 0 4 2
      + MvPolynomial.C (-2:ℂ)*chargedTripleCenteredMonomial q w 0 3 3
      + MvPolynomial.C (1:ℂ)*chargedTripleCenteredMonomial q w 0 2 4 := by
  simp only [chargedTripleLocalDelta,chargedTripleCenteredMonomial,map_one,map_neg,map_ofNat]
  ring

noncomputable def chargedTripleDeltaJetTerm (q : ℕ) (w : ℂ) (a b c r s t : ℕ)
    (z : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) : MvPolynomial (Fin q) ℂ :=
  MvPolynomial.C z*(MvPolynomial.C (chargedTripleFalling a r:ℂ)*
    (MvPolynomial.C (chargedTripleFalling b s:ℂ)*
    (MvPolynomial.C (chargedTripleFalling c t:ℂ)*
      chargedTripleJet q w (a-r) (b-s) (c-t) H)))

theorem chargedTripleJet_deltaSq_formula (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c ((chargedTripleLocalDelta q)^2*H)=
      chargedTripleDeltaJetTerm q w a b c 4 2 0 (1:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 4 1 1 (-2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 4 0 2 (1:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 3 3 0 (-2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 3 2 1 (2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 3 1 2 (2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 3 0 3 (-2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 2 4 0 (1:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 2 3 1 (2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 2 2 2 (-6:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 2 1 3 (2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 2 0 4 (1:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 1 4 1 (-2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 1 3 2 (2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 1 2 3 (2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 1 1 4 (-2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 0 4 2 (1:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 0 3 3 (-2:ℂ) H
      + chargedTripleDeltaJetTerm q w a b c 0 2 4 (1:ℂ) H := by
  rw [chargedTripleLocalDeltaSq_centered q w]
  simp only [add_mul,mul_assoc,chargedTripleJet_add,chargedTripleJet_Cmul,
    chargedTripleJet_centeredMonomial,chargedTripleDeltaJetTerm]

private theorem chargedTripleDeltaJetTerm_zero (q : ℕ) (w : ℂ) (a b c r s t : ℕ)
    (z : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) (h : a+b+c<r+s+t) :
    chargedTripleDeltaJetTerm q w a b c r s t z H=0 := by
  unfold chargedTripleDeltaJetTerm
  rw [←chargedTripleJet_centeredMonomial,
    chargedTripleJet_centeredMonomial_zero q w a b c r s t H h,mul_zero]

/-- True local Taylor order of Δ3² times ANY symbolic H. -/
theorem chargedTripleJet_deltaSq_zero_lt6 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) (h : a+b+c<6) :
    chargedTripleJet q w a b c ((chargedTripleLocalDelta q)^2*H)=0 := by
  rw [chargedTripleJet_deltaSq_formula]
  simp only [chargedTripleDeltaJetTerm_zero q w a b c 4 2 0 (1:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 4 1 1 (-2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 4 0 2 (1:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 3 3 0 (-2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 3 2 1 (2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 3 1 2 (2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 3 0 3 (-2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 2 4 0 (1:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 2 3 1 (2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 2 2 2 (-6:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 2 1 3 (2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 2 0 4 (1:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 1 4 1 (-2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 1 3 2 (2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 1 2 3 (2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 1 1 4 (-2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 0 4 2 (1:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 0 3 3 (-2:ℂ) H (by omega),
    chargedTripleDeltaJetTerm_zero q w a b c 0 2 4 (1:ℂ) H (by omega),zero_add]

theorem chargedTripleJet_deltaSq_024 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 2 4 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (48:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_033 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 3 3 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (-72:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_114 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 1 1 4 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (-48:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_132 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 1 3 2 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (24:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_213 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 2 1 3 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (24:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_222 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 2 2 2 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (-48:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_123 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 1 2 3 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (24:ℂ)*chargedTripleJet q w 0 0 0 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_223 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 2 2 3 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (48:ℂ)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (48:ℂ)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (-144:ℂ)*chargedTripleJet q w 0 0 1 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_133 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 1 3 3 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (-72:ℂ)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (72:ℂ)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (72:ℂ)*chargedTripleJet q w 0 0 1 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

theorem chargedTripleJet_deltaSq_124 (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 1 2 4 ((chargedTripleLocalDelta q)^2*H)=
      MvPolynomial.C (48:ℂ)*chargedTripleJet q w 1 0 0 H+
      MvPolynomial.C (-96:ℂ)*chargedTripleJet q w 0 1 0 H+
      MvPolynomial.C (96:ℂ)*chargedTripleJet q w 0 0 1 H := by
  rw [chargedTripleJet_deltaSq_formula]
  norm_num [chargedTripleDeltaJetTerm,chargedTripleFalling,map_natCast,map_ofNat,map_neg] <;> ring

end FQHEResearch
