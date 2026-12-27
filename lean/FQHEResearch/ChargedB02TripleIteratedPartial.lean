import FQHEResearch.ChargedPairJets

namespace FQHEResearch
open MvPolynomial

/-- Actual iteration of the accepted multivariate partial derivative. -/
noncomputable def chargedIterPartial {q : ℕ} (i : Fin (q+1)) :
    ℕ→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | 0,H=>H
  | r+1,H=>chargedPartial i (chargedIterPartial i r H)

theorem chargedIterPartial_add {q : ℕ} (i : Fin (q+1)) (r : ℕ)
    (H K : MvPolynomial (Fin (q+1)) ℂ) :
    chargedIterPartial i r (H+K)=chargedIterPartial i r H+chargedIterPartial i r K := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [chargedIterPartial,ih,chargedPartial_add]

private theorem chargedIterPartial_step_Cmul {q : ℕ} (i : Fin (q+1)) (c : ℂ)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (MvPolynomial.C c*H)=MvPolynomial.C c*chargedPartial i H := by
  rw [chargedPartial_mul,chargedPartial_C,zero_mul,zero_add]

theorem chargedIterPartial_Cmul {q : ℕ} (i : Fin (q+1)) (r : ℕ) (c : ℂ)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedIterPartial i r (MvPolynomial.C c*H)=MvPolynomial.C c*chargedIterPartial i r H := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [chargedIterPartial,ih,chargedIterPartial_step_Cmul]

/-- No derivative at a different particle can hit its linear factor. -/
theorem chargedIterPartial_linear_other {q : ℕ} (i j : Fin (q+1)) (h : j≠i)
    (w : ℂ) (r : ℕ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedIterPartial i r ((MvPolynomial.X j-MvPolynomial.C w)*H)=
      (MvPolynomial.X j-MvPolynomial.C w)*chargedIterPartial i r H := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chargedIterPartial,ih,chargedPartial_mul,chargedPartial_sub,
      chargedPartial_X,if_neg h,chargedPartial_C,sub_zero,zero_mul,zero_add]

/-- Exact repeated Leibniz on a linear factor. There is only one
possible derivative on the factor, with its multiplicity r+1.
This is applied at the common trimer center, where the factor is zero. -/
theorem chargedIterPartial_linear_same_succ {q : ℕ} (i : Fin (q+1))
    (w : ℂ) (r : ℕ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedIterPartial i (r+1) ((MvPolynomial.X i-MvPolynomial.C w)*H)=
      (MvPolynomial.X i-MvPolynomial.C w)*chargedIterPartial i (r+1) H+
      MvPolynomial.C ((r+1:ℕ):ℂ)*chargedIterPartial i r H := by
  induction r with
  | zero =>
    simp only [chargedIterPartial,chargedPartial_mul,chargedPartial_sub,chargedPartial_X,
      if_pos rfl,if_true,chargedPartial_C,sub_zero,one_mul,Nat.zero_add,Nat.cast_one,map_one]
    ring
  | succ r ih =>
    change chargedPartial i (chargedIterPartial i (r+1) ((MvPolynomial.X i-MvPolynomial.C w)*H))=_
    rw [ih,chargedPartial_add,chargedPartial_mul,chargedIterPartial_step_Cmul]
    simp only [chargedPartial_sub,chargedPartial_X,if_pos rfl,if_true,chargedPartial_C,
      sub_zero,one_mul,chargedIterPartial,Nat.cast_succ,map_add,map_one]
    ring

end FQHEResearch
