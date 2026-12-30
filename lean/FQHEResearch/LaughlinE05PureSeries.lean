import FQHEResearch.LaughlinE05Recurrence

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
noncomputable section

variable {K : Type} [Field K]

theorem pure_elem (K : Type) [Field K] (a j : ℕ) : Pure j (elem K a j) := by
  unfold elem
  split
  · subst j
    exact MvPolynomial.isWeightedHomogeneous_one _ _
  split
  · exact MvPolynomial.isWeightedHomogeneous_X K wt j
  · exact pure_zero _

theorem pure_factor_coeff (K : Type) [Field K] (a r k j : ℕ) :
    Pure j (factor K a r k j) := by
  simpa only [zero_add] using (pure_cast (K := K) (k+(r-1)*j)).mul (pure_elem K a j)

theorem pure_H (K : Type) [Field K] (a n : ℕ) :
    Pure n (coeff _ n (seriesH K a)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [seriesH_zero]; exact MvPolynomial.isWeightedHomogeneous_one _ _
    | succ n =>
      have h := congrArg (coeff (Coord K) (n+1)) (inverse_series K a)
      rw [coeff_mul,Nat.sum_antidiagonal_succ] at h
      simp only [coeff_seriesE,elem_zero,one_mul,coeff_one,Nat.succ_ne_zero,
        if_false] at h
      rw [eq_neg_of_add_eq_zero_left h]
      apply (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      rintro ⟨i,j⟩ hij
      have e : i+j=n := mem_antidiagonal.mp hij
      apply (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
      rw [show ((n+1:ℕ) : ℤ) = ((i+1:ℕ):ℤ)+j by omega]
      exact (pure_elem K a (i+1)).mul (ih j (by omega))

theorem pure_gen (K : Type) [Field K] (a r n : ℕ) : Pure n (gen K a r n) := by
  induction r generalizing n with
  | zero =>
    rw [gen,pow_zero,coeff_one]
    split
    · subst n; exact MvPolynomial.isWeightedHomogeneous_one _ _
    · exact pure_zero _
  | succ r ih =>
    rw [gen,pow_succ,coeff_mul]
    apply MvPolynomial.IsWeightedHomogeneous.sum
    rintro ⟨i,j⟩ hij
    have e : i+j=n := mem_antidiagonal.mp hij
    rw [show (n : ℤ) = (i:ℤ)+j by omega]
    exact (ih i).mul (pure_H K a j)

theorem pure_sub {p q : Coord K} {n : ℤ} (hp : Pure n p) (hq : Pure n q) :
    Pure n (p-q) :=
  (MvPolynomial.weightedHomogeneousSubmodule K wt n).sub_mem hp hq

end
end FQHEResearch.LaughlinE05
