import FQHEResearch.JainPrefixLeading

open scoped BigOperators
namespace FQHEResearch.JainPrefixLeadingProduct
open FQHEResearch.JainPrefixLeading

def homogeneousPrefix {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n) : Prop :=
  ∀ d,MvPolynomial.coeff d P≠0 → atMinimum B d

theorem leadingPrefix_homogeneous {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n) :
    homogeneousPrefix B (leadingPrefix B P) := by
  intro d h
  by_contra hn
  apply h
  rw [coeff_leadingPrefix,if_neg hn]

theorem homogeneous_minimum {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n)
    (h : homogeneousPrefix B P) : minimumPrefix B P :=
  fun d hd j => (h d hd j).le

theorem homogeneous_leading_eq {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n)
    (h : homogeneousPrefix B P) : leadingPrefix B P=P := by
  classical
  ext d
  rw [coeff_leadingPrefix]
  by_cases hnon : MvPolynomial.coeff d P=0
  · simp [hnon]
  · rw [if_pos (h d hnon)]

theorem homogeneousPrefix_mul {n : ℕ} (B C : Fin (n+1) → ℕ) (P Q : Poly n)
    (hp : homogeneousPrefix B P) (hq : homogeneousPrefix C Q) :
    homogeneousPrefix (fun j => B j+C j) (P*Q) := by
  classical
  intro d hnon j
  by_contra hn
  apply hnon
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro e he
  have hsum := Finset.mem_antidiagonal.mp he
  by_cases hP : MvPolynomial.coeff e.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff e.2 Q=0
  · simp [hQ]
  have heq := prefixDegree_add j.val e.1 e.2
  rw [hsum,← hp e.1 hP j,← hq e.2 hQ j] at heq
  dsimp at *
  omega

/-- EXACT leading component of actual multivariate polynomial
product: simultaneous lower degrees imply extraction commutes with
multiplication. Not just equality at one selected coefficient. -/
theorem leadingPrefix_mul {n : ℕ} (B C : Fin (n+1) → ℕ) (P Q : Poly n)
    (hp : minimumPrefix B P) (hq : minimumPrefix C Q) :
    leadingPrefix (fun j=>B j+C j) (P*Q)=leadingPrefix B P*leadingPrefix C Q := by
  classical
  ext d
  rw [coeff_leadingPrefix]
  by_cases he : atMinimum (fun j=>B j+C j) d
  · rw [if_pos he]
    exact product_coeff_at_prefix_minimum B C P Q hp hq d (fun j => (he j).symm)
  · rw [if_neg he]
    symm
    by_contra hn
    exact he (homogeneousPrefix_mul B C _ _
      (leadingPrefix_homogeneous B P) (leadingPrefix_homogeneous C Q) d hn)

end FQHEResearch.JainPrefixLeadingProduct
