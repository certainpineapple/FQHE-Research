import FQHEResearch.ChargedB02TripleJetLinearFactor
import FQHEResearch.ChargedRowOperatorCommutation
import FQHEResearch.ChargedWClearedRow

namespace FQHEResearch
open Polynomial
open MvPolynomial

/-- Commutation with an additional genuine physical derivative. -/
theorem chargedIterPartial_commute_partial {q : ℕ} (i j : Fin (q+1)) (r : ℕ)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedIterPartial i r (chargedPartial j H)=
      chargedPartial j (chargedIterPartial i r H) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chargedIterPartial,ih]
    exact chargedPartial_commute i j _

theorem chargedIterPartial_lift_other {q : ℕ} (i j : Fin (q+1)) (hne : j≠i)
    (r : ℕ) (A : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedIterPartial i r (chargedLiftRow j A*H)=
      chargedLiftRow j A*chargedIterPartial i r H := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chargedIterPartial,ih,chargedPartial_mul,chargedPartial_lift_other i j hne,
      zero_mul,zero_add]

/-- Evaluation of any lifted actual physical row coefficient at its
common center.  Derived from the ring homomorphism on X. -/
theorem chargedTripleSpecialize_lift (q : ℕ) (w : ℂ) (i : Fin (q+3))
    (hi : chargedTripleSpecialize q w (MvPolynomial.X i)=MvPolynomial.C w)
    (A : ℂ[X]) :
    chargedTripleSpecialize q w (chargedLiftRow i A)=MvPolynomial.C (A.eval w) := by
  induction A using Polynomial.induction_on' with
  | add p r hp hr => simp only [chargedLiftRow_add,map_add,hp,hr,Polynomial.eval_add]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.eval_monomial,
      hi,map_mul,map_pow,chargedTripleSpecialize_C]

theorem chargedTripleJet_partial0 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (chargedPartial 0 H)=chargedTripleJet q w (a+1) b c H := by
  unfold chargedTripleJet
  rw [chargedIterPartial_commute_partial (2 : Fin (q+3)) 0 c,
    chargedIterPartial_commute_partial (1 : Fin (q+3)) 0 b,
    chargedIterPartial_commute_partial (0 : Fin (q+3)) 0 a]
  rfl

theorem chargedTripleJet_partial1 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (chargedPartial 1 H)=chargedTripleJet q w a (b+1) c H := by
  unfold chargedTripleJet
  rw [chargedIterPartial_commute_partial (2 : Fin (q+3)) 1 c,
    chargedIterPartial_commute_partial (1 : Fin (q+3)) 1 b]
  rfl

theorem chargedTripleJet_partial2 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (chargedPartial 2 H)=chargedTripleJet q w a b (c+1) H := by
  unfold chargedTripleJet
  rw [chargedIterPartial_commute_partial (2 : Fin (q+3)) 2 c]
  rfl

private theorem chargedTripleRow_ne01 (q : ℕ) : (0 : Fin (q+3))≠1 := by
  intro h; have hv := congrArg Fin.val h; change 0=1 at hv; omega
private theorem chargedTripleRow_ne02 (q : ℕ) : (0 : Fin (q+3))≠2 := by
  intro h; have hv := congrArg Fin.val h; change 0=2 at hv; omega
private theorem chargedTripleRow_ne12 (q : ℕ) : (1 : Fin (q+3))≠2 := by
  intro h; have hv := congrArg Fin.val h; change 1=2 at hv; omega

/-- Zeroth extraction derivative at slot 0; other derivative orders
arbitrary. -/
theorem chargedTripleJet_lift0 (q : ℕ) (w : ℂ) (b c : ℕ) (A : ℂ[X])
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 b c (@chargedLiftRow (q+2) 0 A*H)=
      MvPolynomial.C (A.eval w)*chargedTripleJet q w 0 b c H := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_lift_other (q+2) 2 0 (chargedTripleRow_ne02 q) c A]
  rw [@chargedIterPartial_lift_other (q+2) 1 0 (chargedTripleRow_ne01 q) b A]
  have hz (P : MvPolynomial (Fin (q+3)) ℂ) :
      @chargedIterPartial (q+2) 0 0 P = P := by rfl
  simp only [hz,map_mul,chargedTripleSpecialize_lift q w 0 (chargedTripleSpecialize_X0 q w)]

/-- First extraction derivative at slot 1, including the coefficient
derivative. -/
theorem chargedTripleJet_lift1 (q : ℕ) (w : ℂ) (a c : ℕ) (A : ℂ[X])
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a 1 c (chargedLiftRow 1 A*H)=
      MvPolynomial.C (A.derivative.eval w)*chargedTripleJet q w a 0 c H+
      MvPolynomial.C (A.eval w)*chargedTripleJet q w a 1 c H := by
  simp only [chargedTripleJet,chargedIterPartial,
    chargedIterPartial_lift_other (2 : Fin (q+3)) 1 (chargedTripleRow_ne12 q),
    chargedPartial_mul,chargedPartial_lift_same,chargedIterPartial_add,
    chargedIterPartial_lift_other (0 : Fin (q+3)) 1 (Ne.symm (chargedTripleRow_ne01 q)),
    map_add,map_mul,chargedTripleSpecialize_lift q w 1 (chargedTripleSpecialize_X1 q w)]

/-- Second extraction derivative at slot 2, including ALL two
Leibniz coefficient derivatives. -/
theorem chargedTripleJet_lift2 (q : ℕ) (w : ℂ) (a b : ℕ) (A : ℂ[X])
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b 2 (chargedLiftRow 2 A*H)=
      MvPolynomial.C (A.derivative.derivative.eval w)*chargedTripleJet q w a b 0 H+
      MvPolynomial.C (2:ℂ)*MvPolynomial.C (A.derivative.eval w)*chargedTripleJet q w a b 1 H+
      MvPolynomial.C (A.eval w)*chargedTripleJet q w a b 2 H := by
  simp only [chargedTripleJet,chargedIterPartial,chargedPartial_add,
    chargedPartial_mul,chargedPartial_lift_same,chargedIterPartial_add,
    chargedIterPartial_lift_other (1 : Fin (q+3)) 2 (Ne.symm (chargedTripleRow_ne12 q)),
    chargedIterPartial_lift_other (0 : Fin (q+3)) 2 (Ne.symm (chargedTripleRow_ne02 q)),
    map_mul,map_add,chargedTripleSpecialize_lift q w 2 (chargedTripleSpecialize_X2 q w),
    map_ofNat]
  ring

end FQHEResearch
