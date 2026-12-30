import FQHEResearch.JainA02HighestWeightDegree
import FQHEResearch.JainA02GlobalRaise

/-! The actual ordered partial derivatives of Eq. (83). A coefficient
at the origin carries precisely one factorial per differentiated slot. -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02HighestWeightDegree JainA02GlobalRaise

abbrev Label (k : ℕ) := Fin (k+1) →₀ ℕ
variable {k : ℕ}

theorem partial_coeff (i : Fin (k+1)) (F : P k) (d : Label k) :
    coeff d (chargedPartial i F) =
      ((d i:ℂ)+1) * coeff (Finsupp.single i 1 + d) F := by
  have h := vector_euler_coeff {i} F (Finsupp.single i 1 + d)
  simp only [vectorField,Finset.sum_singleton,subsetDegree,Finsupp.add_apply,
    Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one] at h
  rw [X_pow_eq_monomial,coeff_monomial_mul,one_mul,add_comm (1:ℂ)] at h
  exact h

theorem partial_pow (i : Fin (k+1)) (m : ℕ) (F : P k) (d : Label k) (hd : d i = 0) :
    coeff d ((chargedPartial i)^[m] F) =
      (m.factorial:ℂ) * coeff (Finsupp.single i m + d) F := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih,partial_coeff,Finsupp.add_apply,
      Finsupp.single_eq_same,hd,add_zero,← add_assoc,← Finsupp.single_add,
      Nat.add_comm 1 m,Nat.factorial_succ]
    push_cast
    ring

noncomputable def derivatives (a : Label k) : List (Fin (k+1)) → P k → P k
  | [], F => F
  | i :: l, F => derivatives a l ((chargedPartial i)^[a i] F)

theorem derivatives_coeff (a : Label k) (l : List (Fin (k+1))) (hl : l.Nodup) (F : P k) :
    coeff 0 (derivatives a l F) =
      (∏ i ∈ l.toFinset, ((a i).factorial:ℂ)) *
        coeff (∑ i ∈ l.toFinset, Finsupp.single i (a i)) F := by
  induction l generalizing F with
  | nil => simp [derivatives]
  | cons i l ih =>
    have hn : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    have he : (∑ j ∈ l.toFinset, Finsupp.single j (a j)) i = 0 := by
      simp [Finsupp.finset_sum_apply,Finsupp.single_apply,hn]
    rw [derivatives,ih (List.nodup_cons.mp hl).2,partial_pow _ _ _ _ he,
      List.toFinset_cons,Finset.sum_insert hn,Finset.prod_insert hn,mul_left_comm,mul_assoc]

noncomputable def jet (a : Label k) (F : P k) := derivatives a (List.finRange (k+1)) F

noncomputable def factorials (a : Label k) : ℂ := ∏ i, ((a i).factorial:ℂ)

theorem factorials_ne (a : Label k) : factorials a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem jet_zero (a : Label k) (F : P k) : coeff 0 (jet a F) = factorials a * coeff a F := by
  have h : (∑ j, Finsupp.single j (a j)) = a := by
    ext i
    simp [Finsupp.finset_sum_apply,Finsupp.single_apply]
  rw [jet,derivatives_coeff _ _ (List.nodup_finRange _),
    show (List.finRange (k+1)).toFinset = Finset.univ by ext; simp,h,factorials]

theorem jet_raise (a : Label k) (F : P k) : globalRaise (jet a F) = jet a (globalRaise F) := by
  have hc (i : Fin (k+1)) : Function.Commute globalRaise (chargedPartial i) :=
    globalRaise_partial i
  unfold jet
  generalize List.finRange (k+1) = l
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [derivatives,derivatives,ih,(hc i).iterate_right (a i) F]

end FQHEResearch.JainA07