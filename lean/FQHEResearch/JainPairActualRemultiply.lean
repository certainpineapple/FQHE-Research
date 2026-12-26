import FQHEResearch.JainPrefixLeading
import Mathlib.Algebra.MvPolynomial.CommRing

open scoped BigOperators
namespace FQHEResearch.JainPairActualRemultiply
open FQHEResearch.JainPrefixLeading

abbrev Particle (n : ℕ) := Fin n × Bool

def earlyPowerBound {n : ℕ} (P : Poly n) (a : Particle n) (r : ℕ) : Prop :=
  ∀ d, MvPolynomial.coeff d P≠0 → r≤d a

/-- The coefficient of literal X_a times an actual multivariate
polynomial is zero at a's lower bound. This handles also r=0,
where formal subtraction of an exponent would otherwise be invalid. -/
theorem at_lower_bound_X_mul_zero {n : ℕ} (P : Poly n) (a : Particle n)
    (r : ℕ) (h : earlyPowerBound P a r) (d : Exponent n) (hd : d a=r) :
    MvPolynomial.coeff d ((MvPolynomial.X a : Poly n)*P)=0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro e he
  have he' : e.1+e.2=d := Finset.mem_antidiagonal.mp he
  by_cases hX : e.1=Finsupp.single a 1
  · rw [hX] at he'
    have hh := congrArg (fun z : Exponent n => z a) he'
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,hd] at hh
    have hz : MvPolynomial.coeff e.2 P=0 := by
      by_contra hn
      have hmin := h _ hn
      omega
    rw [hz,mul_zero]
  · have hz : MvPolynomial.coeff e.1 (MvPolynomial.X a : Poly n)=0 := by
      simp [MvPolynomial.X,MvPolynomial.coeff_monomial,hX,Ne.symm hX]
    rw [hz,zero_mul]

/-- Exact coefficient when shifting an exponent by X_a. This
is an actual MvPolynomial coefficient identity, not a coefficient
of an independently constructed local polynomial. -/
theorem coefficient_X_shift {n : ℕ} (P : Poly n) (a : Particle n) (d : Exponent n) :
    MvPolynomial.coeff (Finsupp.single a 1+d) ((MvPolynomial.X a : Poly n)*P)=
      MvPolynomial.coeff d P := by
  change MvPolynomial.coeff (Finsupp.single a 1+d)
    (MvPolynomial.monomial (Finsupp.single a 1) 1*P)=_
  rw [MvPolynomial.coeff_monomial_mul]
  simp

/-- For a single actual cross- or within-pair factor, the lowest
early exponent R is unchanged upon multiplying by X_b-X_a. -/
theorem multiply_pair_R {n : ℕ} (P : Poly n) (a b : Particle n)
    (hne : a≠b) (r : ℕ) (h : earlyPowerBound P a r)
    (d : Exponent n) (hd : d a=r) :
    MvPolynomial.coeff (Finsupp.single b 1+d)
      (((MvPolynomial.X b : Poly n)-MvPolynomial.X a)*P)=MvPolynomial.coeff d P := by
  rw [sub_mul,MvPolynomial.coeff_sub,coefficient_X_shift]
  have he : ((Finsupp.single b 1 : Exponent n)+d) a=r := by
    simp [Finsupp.add_apply,Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm hne),hd]
  rw [at_lower_bound_X_mul_zero P a r h _ he,sub_zero]

/-- In the S channel, the actual coefficient changes by exactly
minus the previous R coefficient. The two shifts must describe
the same actual target exponent vector, explicitly enforced. -/
theorem multiply_pair_S {n : ℕ} (P : Poly n) (a b : Particle n)
    (R S : Exponent n) (he : Finsupp.single b 1+S=Finsupp.single a 1+R) :
    MvPolynomial.coeff (Finsupp.single b 1+S)
      (((MvPolynomial.X b : Poly n)-MvPolynomial.X a)*P)=
       MvPolynomial.coeff S P-MvPolynomial.coeff R P := by
  rw [sub_mul,MvPolynomial.coeff_sub,coefficient_X_shift,
    he,coefficient_X_shift]

theorem earlyPowerBound_X_mul {n : ℕ} (P : Poly n) (a b : Particle n)
    (r : ℕ) (h : earlyPowerBound P a r) :
    earlyPowerBound ((MvPolynomial.X b : Poly n)*P) a r := by
  classical
  intro d hd
  by_contra hneg
  apply hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro e he
  have he' : e.1+e.2=d := Finset.mem_antidiagonal.mp he
  have hh := congrArg (fun z : Exponent n => z a) he'
  simp only [Finsupp.add_apply] at hh
  have hz : MvPolynomial.coeff e.2 P=0 := by
    by_contra hn
    have hmin := h _ hn
    omega
  rw [hz,mul_zero]

theorem earlyPowerBound_pair_mul {n : ℕ} (P : Poly n) (a b c : Particle n)
    (r : ℕ) (h : earlyPowerBound P c r) :
    earlyPowerBound (((MvPolynomial.X b : Poly n)-MvPolynomial.X a)*P) c r := by
  intro d hd
  by_contra hh
  apply hd
  rw [sub_mul,MvPolynomial.coeff_sub]
  have he (i : Particle n) : MvPolynomial.coeff d ((MvPolynomial.X i : Poly n)*P)=0 := by
    by_contra hn
    exact hh (earlyPowerBound_X_mul P c i r h d hn)
  rw [he a,he b,sub_self]

end FQHEResearch.JainPairActualRemultiply
