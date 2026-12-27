import FQHEResearch.JainA05Detector
import FQHEResearch.JainA05PairSweep

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {q : ℕ}

@[simp] theorem shift_C (z : Fin (q+1) → ℂ) (a : ℂ) :
    shift z (C a) = C a := by simp [shift]

@[simp] theorem shift_X (z : Fin (q+1) → ℂ) (i : Fin (q+1)) :
    shift z (X i) = C (z i) + X i := by simp [shift]

theorem shift_diff (z : Fin (q+1) → ℂ) (i : Fin (q+1)) :
    shift z (X i - C (z i)) = X i := by simp

theorem high_coeff (d : Exp q) (i : Fin (q+1)) (F : P q) {r : ℕ} (h : d i < r) :
    coeff d (X i^r * F) = 0 := by
  rw [X_pow_eq_monomial,coeff_monomial_mul',if_neg]
  exact fun hh => (not_le_of_gt h) (by simpa using hh i)

def prepend {α : Type*} (u v : α) (z : Fin (q+1) → α) : Fin (q+3) → α :=
  Fin.cons u (Fin.cons v z)

@[simp] theorem prepend_zero {α : Type*} (u v : α) (z : Fin (q+1) → α) :
    prepend u v z 0 = u := rfl
@[simp] theorem prepend_one {α : Type*} (u v : α) (z : Fin (q+1) → α) :
    prepend u v z 1 = v := rfl
@[simp] theorem prepend_succ {α : Type*} (u v : α) (z : Fin (q+1) → α) (i : Fin (q+1)) :
    prepend u v z i.succ.succ = z i := by simp [prepend]

noncomputable def atPair (a b : ℕ) (w : ℂ) (z : Fin (q+1) → ℂ) (d : Exp q) :
    P (q+2) →ₗ[ℂ] ℂ :=
  (lcoeff ℂ ((d.cons b).cons a)).comp (shift (prepend w w z)).toLinearMap

theorem atPair_zero (w : ℂ) (z : Fin (q+1) → ℂ) (d : Exp q) (F : P (q+2)) :
    atPair 0 0 w z d F = coeff d (shift z (chargedPairSpecialize (q+1) w F)) := by
  change coeff ((d.cons 0).cons 0) (shift _ _) = _
  rw [← finSuccEquiv_coeff_coeff,← finSuccEquiv_coeff_coeff,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
  congr 1
  have hc (n : ℕ) (a : ℂ) :
      MvPolynomial.finSuccEquiv ℂ n (C a) = Polynomial.C (C a) := by
    simp [finSuccEquiv_apply]
  induction F using MvPolynomial.induction_on with
  | C c => simp [hc,chargedPairSpecialize_C]
  | add F G hF hG => simp only [map_add,Polynomial.eval_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,Polynomial.eval_mul,map_mul,Polynomial.eval_mul,hF,map_mul,map_mul]
    congr 1
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · simp [hc,chargedPairSpecialize_X_zero,finSuccEquiv_X_zero]
    · change _ = shift z (chargedPairSpecialize (q+1) w (X 1))
      rw [chargedPairSpecialize_X_one,shift_X]
      simp only [prepend_one,shift_C,map_add,hc,Polynomial.eval_add,Polynomial.eval_C]
      rw [finSuccEquiv_X_succ,Polynomial.eval_C,finSuccEquiv_X_zero,
        Polynomial.eval_X,add_zero]
      rfl
    · simp [hc,chargedPairSpecialize_X_tail,finSuccEquiv_X_succ]

theorem strip_pair (a b r s : ℕ) (d : Exp q) (F : P (q+2)) :
    coeff ((d.cons (s+b)).cons (r+a)) (X 0^r * X 1^s * F) =
      coeff ((d.cons b).cons a) F := by
  have he : ((d.cons (s+b)).cons (r+a)) =
      Finsupp.single 0 r + (Finsupp.single 1 s + (d.cons b).cons a) := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · simp
    · simp only [Finsupp.cons_succ,Finsupp.cons_zero,Finsupp.add_apply]
      simp [Fin.succ_zero_eq_one]
    · rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero _))]
      rw [Finsupp.single_eq_of_ne (show (1 : Fin (q+3)) ≠ l.succ.succ from
        fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h.symm))]
      simp
  rw [he,mul_assoc,X_pow_eq_monomial,X_pow_eq_monomial,coeff_monomial_mul,
    coeff_monomial_mul,one_mul,one_mul]

end FQHEResearch.JainA05Detector
