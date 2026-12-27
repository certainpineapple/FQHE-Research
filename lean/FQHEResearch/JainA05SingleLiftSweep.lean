import FQHEResearch.JainA05SingleLiftProfile

/-! D_(a+1) at yᵢ shifts its exponent by a and multiplies the
coefficient by the old exponent minus c(a+1). -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02HighestWeightDegree JainA02OperatorDeterminant
open JainA05LocalRows JainA05RowSweep

noncomputable def mult (p a d : ℕ) : ℂ := (d:ℂ) - c p * ((a+1:ℕ):ℂ)

theorem D_shift (p a : ℕ) (i : Fin 3) (F : P 2) :
    localRow (D p (Polynomial.X^(a+1))) i F =
      X i ^ a * (X i * chargedPartial i F - C (c p * ((a+1:ℕ):ℂ)) * F) := by
  simp only [localRow_apply,chargedRowAt,D,Polynomial.derivative_X_pow,
    Nat.add_sub_cancel,chargedLiftRow,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_neg,Polynomial.eval₂_natCast,
    map_neg,map_mul,map_natCast]
  ring

theorem D_coeff (p a : ℕ) (i : Fin 3) (F : P 2) (d : Label) :
    coeff (Finsupp.single i a + d) (localRow (D p (Polynomial.X^(a+1))) i F) =
      mult p a (d i) * coeff d F := by
  rw [D_shift,X_pow_eq_monomial,coeff_monomial_mul,one_mul,coeff_sub,coeff_C_mul]
  have he := vector_euler_coeff {i} F d
  simp only [vectorField, Finset.sum_singleton,pow_one,subsetDegree] at he
  rw [he,mult,sub_mul]

noncomputable def increment (w : Fin 3 → ℕ) (s : Finset (Fin 3)) : Label :=
  ∑ i ∈ s, Finsupp.single i (w i)

theorem increment_apply (w : Fin 3 → ℕ) (s : Finset (Fin 3)) (i : Fin 3) :
    increment w s i = if i ∈ s then w i else 0 := by
  simp [increment,Finsupp.finset_sum_apply,Finsupp.single_apply]

theorem sweep_coeff (p : ℕ) (w : Fin 3 → ℕ) (F : P 2) (d : Label)
    (l : List (Fin 3)) (hl : l.Nodup) :
    coeff (increment w l.toFinset + d)
      (sweep (fun i => localRow (D p (Polynomial.X^(w i+1))) i) l F) =
    (∏ i ∈ l.toFinset, mult p (w i) (d i)) * coeff d F := by
  induction l with
  | nil => simp [sweep,increment]
  | cons i l ih =>
    have hn : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    have he : increment w (i::l).toFinset = Finsupp.single i (w i) + increment w l.toFinset := by
      simp only [increment,List.toFinset_cons,Finset.sum_insert hn]
    rw [he,add_assoc,sweep,D_coeff,ih (List.nodup_cons.mp hl).2,
      Finsupp.add_apply,increment_apply,if_neg hn,zero_add,List.toFinset_cons,
      Finset.prod_insert hn,mul_assoc]

theorem tail_coeff (p : ℕ) (w : Fin 3 → ℕ) (F : P 2) (d : Label) :
    coeff (increment w Finset.univ + d)
      (sweepRows F (fun i => D p (Polynomial.X^(w i+1)))) =
    (∏ i, mult p (w i) (d i)) * coeff d F := by
  have H := sweep_coeff p w F d _ (List.nodup_finRange _)
  rw [show (List.finRange 3).toFinset = Finset.univ by ext; simp] at H
  exact H

end FQHEResearch.JainA05SingleLift
