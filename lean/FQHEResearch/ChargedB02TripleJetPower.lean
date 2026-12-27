import FQHEResearch.ChargedB02TripleJetLinearFactor

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

/-- Falling derivative multiplicity, totalized to zero beyond degree. -/
def chargedTripleFalling : ℕ→ℕ→ℕ
  | _,0=>1
  | 0,_+1=>0
  | a+1,r+1=>(a+1)*chargedTripleFalling a r

theorem chargedTripleFalling_zero_of_lt (a r : ℕ) (h : a<r) :
    chargedTripleFalling a r=0 := by
  induction r generalizing a with
  | zero => omega
  | succ r ih =>
    cases a with
    | zero => rfl
    | succ a =>
      have h' : a<r := by omega
      simp [chargedTripleFalling,ih a h']

theorem chargedTripleJet_pow0 (q : ℕ) (w : ℂ) (a b c r : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c ((MvPolynomial.X (0 : Fin (q+3))-MvPolynomial.C w)^r*H)=
      MvPolynomial.C (chargedTripleFalling a r:ℂ)*chargedTripleJet q w (a-r) b c H := by
  induction r generalizing a with
  | zero => simp [chargedTripleFalling]
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    cases a with
    | zero =>
      rw [chargedTripleJet_zero0]
      simp [chargedTripleFalling]
    | succ a =>
      rw [chargedTripleJet_succ0,ih]
      simp [chargedTripleFalling,Nat.cast_mul,map_mul,mul_assoc]

theorem chargedTripleJet_pow1 (q : ℕ) (w : ℂ) (a b c r : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c ((MvPolynomial.X (1 : Fin (q+3))-MvPolynomial.C w)^r*H)=
      MvPolynomial.C (chargedTripleFalling b r:ℂ)*chargedTripleJet q w a (b-r) c H := by
  induction r generalizing b with
  | zero => simp [chargedTripleFalling]
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    cases b with
    | zero =>
      rw [chargedTripleJet_zero1]
      simp [chargedTripleFalling]
    | succ b =>
      rw [chargedTripleJet_succ1,ih]
      simp [chargedTripleFalling,Nat.cast_mul,map_mul,mul_assoc]

theorem chargedTripleJet_pow2 (q : ℕ) (w : ℂ) (a b c r : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c ((MvPolynomial.X (2 : Fin (q+3))-MvPolynomial.C w)^r*H)=
      MvPolynomial.C (chargedTripleFalling c r:ℂ)*chargedTripleJet q w a b (c-r) H := by
  induction r generalizing c with
  | zero => simp [chargedTripleFalling]
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    cases c with
    | zero =>
      rw [chargedTripleJet_zero2]
      simp [chargedTripleFalling]
    | succ c =>
      rw [chargedTripleJet_succ2,ih]
      simp [chargedTripleFalling,Nat.cast_mul,map_mul,mul_assoc]

noncomputable def chargedTripleCenteredMonomial (q : ℕ) (w : ℂ) (r s t : ℕ) :
    MvPolynomial (Fin (q+3)) ℂ :=
  (MvPolynomial.X (0 : Fin (q+3))-MvPolynomial.C w)^r*
  (MvPolynomial.X (1 : Fin (q+3))-MvPolynomial.C w)^s*
  (MvPolynomial.X (2 : Fin (q+3))-MvPolynomial.C w)^t

theorem chargedTripleJet_centeredMonomial (q : ℕ) (w : ℂ) (a b c r s t : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (chargedTripleCenteredMonomial q w r s t*H)=
      MvPolynomial.C (chargedTripleFalling a r:ℂ)*
      (MvPolynomial.C (chargedTripleFalling b s:ℂ)*
      (MvPolynomial.C (chargedTripleFalling c t:ℂ)*
        chargedTripleJet q w (a-r) (b-s) (c-t) H)) := by
  simp only [chargedTripleCenteredMonomial,mul_assoc,chargedTripleJet_pow0,
    chargedTripleJet_pow1,chargedTripleJet_pow2]

theorem chargedTripleJet_centeredMonomial_zero (q : ℕ) (w : ℂ)
    (a b c r s t : ℕ) (H : MvPolynomial (Fin (q+3)) ℂ)
    (h : a+b+c<r+s+t) :
    chargedTripleJet q w a b c (chargedTripleCenteredMonomial q w r s t*H)=0 := by
  rw [chargedTripleJet_centeredMonomial]
  by_cases ha : a<r
  · simp [chargedTripleFalling_zero_of_lt _ _ ha]
  · by_cases hb : b<s
    · simp [chargedTripleFalling_zero_of_lt _ _ hb]
    · have hc : c<t := by omega
      simp [chargedTripleFalling_zero_of_lt _ _ hc]

end FQHEResearch
