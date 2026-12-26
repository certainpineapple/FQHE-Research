import FQHEResearch.JainPairActualRemultiply

open scoped BigOperators
namespace FQHEResearch.JainPairPowerRemultiply
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPairActualRemultiply

noncomputable def pairDifference {n : ℕ} (a b : Particle n) : Poly n :=
  MvPolynomial.X b-MvPolynomial.X a

noncomputable def laterShift {n : ℕ} (b : Particle n) (k : ℕ) (d : Exponent n) : Exponent n :=
  Finsupp.single b k+d

theorem laterShift_zero {n : ℕ} (b : Particle n) (d : Exponent n) : laterShift b 0 d=d := by
  simp [laterShift]

theorem laterShift_succ {n : ℕ} (b : Particle n) (k : ℕ) (d : Exponent n) :
    laterShift b (k+1) d=Finsupp.single b 1+laterShift b k d := by
  ext i
  by_cases h : i=b <;> simp [laterShift,h,Finsupp.single_eq_of_ne,add_assoc,add_comm,add_left_comm]

theorem earlyBound_pow {n : ℕ} (P : Poly n) (a b c : Particle n)
    (r k : ℕ) (h : earlyPowerBound P c r) :
    earlyPowerBound (pairDifference a b^k*P) c r := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact earlyPowerBound_pair_mul _ a b c r ih

/-- All positive powers and all actual coefficients, not just one
pair or a formal ordinary local-polynomial model. -/
theorem R_power_remultiply {n : ℕ} (P : Poly n) (a b : Particle n)
    (hne : a≠b) (r k : ℕ) (h : earlyPowerBound P a r)
    (R : Exponent n) (hR : R a=r) :
    MvPolynomial.coeff (laterShift b k R) (pairDifference a b^k*P)=
      MvPolynomial.coeff R P := by
  induction k with
  | zero => simp [laterShift_zero]
  | succ k ih =>
    rw [laterShift_succ,pow_succ',mul_assoc]
    have he : laterShift b k R a=r := by
      simp [laterShift,Finsupp.add_apply,Finsupp.single_eq_of_ne hne,
        Finsupp.single_eq_of_ne (Ne.symm hne),hR]
    change MvPolynomial.coeff (Finsupp.single b 1+laterShift b k R) (((MvPolynomial.X b : Poly n)-MvPolynomial.X a)*(pairDifference a b^k*P))=_
    rw [multiply_pair_R _ a b hne r (earlyBound_pow P a b a r k h) _ he,ih]

theorem S_power_remultiply {n : ℕ} (P : Poly n) (a b : Particle n)
    (hne : a≠b) (r k : ℕ) (h : earlyPowerBound P a r)
    (R S : Exponent n) (hR : R a=r)
    (he : Finsupp.single b 1+S=Finsupp.single a 1+R) :
    MvPolynomial.coeff (laterShift b k S) (pairDifference a b^k*P)=
      MvPolynomial.coeff S P-(k : ℝ)*MvPolynomial.coeff R P := by
  induction k with
  | zero => simp [laterShift_zero]
  | succ k ih =>
    rw [laterShift_succ,pow_succ',mul_assoc]
    have hh : Finsupp.single b 1+laterShift b k S=
        Finsupp.single a 1+laterShift b k R := by
      unfold laterShift
      calc
        _ = Finsupp.single b k+(Finsupp.single b 1+S) := by ac_rfl
        _ = Finsupp.single b k+(Finsupp.single a 1+R) := by rw [he]
        _ = _ := by ac_rfl
    change MvPolynomial.coeff (Finsupp.single b 1+laterShift b k S) (((MvPolynomial.X b : Poly n)-MvPolynomial.X a)*(pairDifference a b^k*P))=_
    rw [multiply_pair_S _ a b _ _ hh,ih,
      R_power_remultiply P a b hne r k h R hR]
    simp only [Nat.cast_succ]
    ring

/-- EXACT q→p change under an actual difference power (including
p<q). No division, coefficient fitting or assumed transfer
identity is required. R unchanged and S_p=S_q+(q-p)R_q. -/
theorem actual_pair_change {n : ℕ} (P : Poly n) (a b : Particle n)
    (hne : a≠b) (r p q : ℕ) (h : earlyPowerBound P a r)
    (R S : Exponent n) (hR : R a=r)
    (he : Finsupp.single b 1+S=Finsupp.single a 1+R) :
    MvPolynomial.coeff (laterShift b p R) (pairDifference a b^p*P)=
      MvPolynomial.coeff (laterShift b q R) (pairDifference a b^q*P) ∧
    MvPolynomial.coeff (laterShift b p S) (pairDifference a b^p*P)=
      MvPolynomial.coeff (laterShift b q S) (pairDifference a b^q*P)+
        ((q : ℝ)-(p : ℝ))*MvPolynomial.coeff (laterShift b q R) (pairDifference a b^q*P) := by
  rw [R_power_remultiply P a b hne r p h R hR,
    R_power_remultiply P a b hne r q h R hR,
    S_power_remultiply P a b hne r p h R S hR he,
    S_power_remultiply P a b hne r q h R S hR he]
  constructor
  · rfl
  · ring

end FQHEResearch.JainPairPowerRemultiply
