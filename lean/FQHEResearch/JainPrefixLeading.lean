import FQHEResearch.JainCrossVandermonde
import Mathlib.Algebra.MvPolynomial.CommRing

open scoped BigOperators
namespace FQHEResearch.JainPrefixLeading

abbrev Exponent (n : ℕ) := (Fin n × Bool) →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Bool) ℝ

def prefixDegree {n : ℕ} (j : ℕ) (d : Exponent n) : ℕ :=
  ∑ i : Fin n × Bool, if i.1.val<j then d i else 0

theorem prefixDegree_add {n : ℕ} (j : ℕ) (d e : Exponent n) :
    prefixDegree j (d+e)=prefixDegree j d+prefixDegree j e := by
  unfold prefixDegree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.1.val<j <;> simp [h,Finsupp.add_apply]

def minimumPrefix {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n) : Prop :=
  ∀ d, MvPolynomial.coeff d P≠0 → ∀ j, B j≤prefixDegree j.val d

def atMinimum {n : ℕ} (B : Fin (n+1) → ℕ) (d : Exponent n) : Prop :=
  ∀ j,B j=prefixDegree j.val d

instance {n : ℕ} (B : Fin (n+1) → ℕ) (d : Exponent n) : Decidable (atMinimum B d) := by
  unfold atMinimum
  infer_instance

noncomputable def leadingPrefix {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n) : Poly n :=
  ∑ d ∈ P.support, if atMinimum B d then
    MvPolynomial.monomial d (MvPolynomial.coeff d P) else 0

/-- Literal simultaneous prefix coefficient extraction; every
coefficient outside the specified minimum multidegree is zero. -/
theorem coeff_leadingPrefix {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n) (d : Exponent n) :
    MvPolynomial.coeff d (leadingPrefix B P)=
      if atMinimum B d then MvPolynomial.coeff d P else 0 := by
  classical
  unfold leadingPrefix
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · by_cases h : atMinimum B d <;> simp [h,MvPolynomial.coeff_monomial]
  · intro e _ hed
    by_cases h : atMinimum B e <;> simp [h,MvPolynomial.coeff_monomial,hed,Ne.symm hed]
  · intro hnot
    have hz : MvPolynomial.coeff d P=0 :=
      not_ne_iff.mp (fun h => hnot (MvPolynomial.mem_support_iff.mpr h))
    by_cases h : atMinimum B d <;> simp [h,hz,MvPolynomial.coeff_monomial]

/-- Actual convolution proof: a product at simultaneous minimum
degree can only use terms at the component minima, for all prefixes.
This formalizes the 'all cross pairs choose later' argument for
multiplication by the common Vandermonde factor. -/
theorem product_coeff_at_prefix_minimum {n : ℕ} (B C : Fin (n+1) → ℕ)
    (P Q : Poly n) (hp : minimumPrefix B P) (hq : minimumPrefix C Q)
    (d : Exponent n) (hd : ∀ j,prefixDegree j.val d=B j+C j) :
    MvPolynomial.coeff d (P*Q)=
      MvPolynomial.coeff d (leadingPrefix B P*leadingPrefix C Q) := by
  classical
  rw [MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro e he
  have he' : e.1+e.2=d := Finset.mem_antidiagonal.mp he
  rw [coeff_leadingPrefix,coeff_leadingPrefix]
  by_cases hP : MvPolynomial.coeff e.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff e.2 Q=0
  · simp [hQ]
  have hB : atMinimum B e.1 := by
    intro j
    have h1 := hp _ hP j
    have h2 := hq _ hQ j
    have hsum := prefixDegree_add j.val e.1 e.2
    rw [he',hd j] at hsum
    omega
  have hC : atMinimum C e.2 := by
    intro j
    have h1 := hp _ hP j
    have h2 := hq _ hQ j
    have hsum := prefixDegree_add j.val e.1 e.2
    rw [he',hd j] at hsum
    omega
  rw [if_pos hB,if_pos hC]

theorem minimumPrefix_mul {n : ℕ} (B C : Fin (n+1) → ℕ)
    (P Q : Poly n) (hp : minimumPrefix B P) (hq : minimumPrefix C Q) :
    minimumPrefix (fun j => B j+C j) (P*Q) := by
  classical
  intro d hnon j
  by_contra hneg
  apply hnon
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro e he
  have he' : e.1+e.2=d := Finset.mem_antidiagonal.mp he
  by_cases hP : MvPolynomial.coeff e.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff e.2 Q=0
  · simp [hQ]
  have h1 := hp _ hP j
  have h2 := hq _ hQ j
  have hsum := prefixDegree_add j.val e.1 e.2
  rw [he'] at hsum
  dsimp at *
  omega

end FQHEResearch.JainPrefixLeading
