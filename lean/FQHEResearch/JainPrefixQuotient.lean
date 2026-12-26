import FQHEResearch.FiniteMvPolynomialDomain
import FQHEResearch.JainOrderedParticle
import FQHEResearch.JainPrefixLeading

open scoped BigOperators
namespace FQHEResearch.JainPrefixQuotient
open FQHEResearch.JainPrefixLeading
instance (n : ℕ) : NoZeroDivisors (Poly n) := by
  letI : NoZeroDivisors (MvPolynomial (Fin (2*n)) ℝ) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℝ (2*n)
  let E := MvPolynomial.renameEquiv ℝ (FQHEResearch.JainOrderedParticle.particleEquiv n)
  constructor
  intro P Q h
  have he := congrArg E h
  simp only [map_mul,map_zero] at he
  rcases mul_eq_zero.mp he with hp|hq
  · left; apply E.injective; simpa using hp
  · right; apply E.injective; simpa using hq

def minimumDegree {n : ℕ} (j c : ℕ) (P : Poly n) : Prop :=
  ∀ d, MvPolynomial.coeff d P≠0 → c≤prefixDegree j d

noncomputable def homogeneousAt {n : ℕ} (j c : ℕ) (P : Poly n) : Poly n :=
  ∑ d ∈ P.support, if prefixDegree j d=c then
    MvPolynomial.monomial d (MvPolynomial.coeff d P) else 0

theorem coeff_homogeneousAt {n : ℕ} (j c : ℕ) (P : Poly n) (d : Exponent n) :
    MvPolynomial.coeff d (homogeneousAt j c P)=
      if prefixDegree j d=c then MvPolynomial.coeff d P else 0 := by
  classical
  unfold homogeneousAt
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · by_cases h : prefixDegree j d=c <;> simp [h,MvPolynomial.coeff_monomial]
  · intro e _ hed
    by_cases h : prefixDegree j e=c <;> simp [h,MvPolynomial.coeff_monomial,hed,Ne.symm hed]
  · intro hnot
    have hz : MvPolynomial.coeff d P=0 :=
      not_ne_iff.mp (fun h => hnot (MvPolynomial.mem_support_iff.mpr h))
    by_cases h : prefixDegree j d=c <;> simp [h,hz,MvPolynomial.coeff_monomial]

theorem exists_nonzero_coeff {n : ℕ} (P : Poly n) (hP : P≠0) :
    ∃ d,MvPolynomial.coeff d P≠0 := by
  classical
  by_contra h
  apply hP
  ext d
  have he : MvPolynomial.coeff d P=0 :=
    not_ne_iff.mp (fun hn => h ⟨d,hn⟩)
  simp [he]

theorem attained_minimumDegree {n : ℕ} (j : ℕ) (P : Poly n) (hP : P≠0) :
    ∃ c,minimumDegree j c P ∧ ∃ d,
      MvPolynomial.coeff d P≠0 ∧ prefixDegree j d=c := by
  classical
  obtain ⟨d,hd⟩ := exists_nonzero_coeff P hP
  let S (c : ℕ) : Prop := ∃ d, MvPolynomial.coeff d P≠0 ∧ prefixDegree j d=c
  have hs : ∃ c,S c := ⟨prefixDegree j d,d,hd,rfl⟩
  refine ⟨Nat.find hs,?_,Nat.find_spec hs⟩
  intro e he
  exact Nat.find_min' hs ⟨e,he,rfl⟩

theorem coeff_product_minimum {n : ℕ} (j c e : ℕ) (P Q : Poly n)
    (hp : minimumDegree j c P) (hq : minimumDegree j e Q)
    (d : Exponent n) (hd : prefixDegree j d=c+e) :
    MvPolynomial.coeff d (P*Q)=
      MvPolynomial.coeff d (homogeneousAt j c P*homogeneousAt j e Q) := by
  classical
  rw [MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v.1+v.2=d := Finset.mem_antidiagonal.mp hv
  rw [coeff_homogeneousAt,coeff_homogeneousAt]
  by_cases hP : MvPolynomial.coeff v.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff v.2 Q=0
  · simp [hQ]
  have h1 := hp _ hP
  have h2 := hq _ hQ
  have hsum := prefixDegree_add j v.1 v.2
  rw [hv',hd] at hsum
  have he1 : prefixDegree j v.1=c := by omega
  have he2 : prefixDegree j v.2=e := by omega
  rw [if_pos he1,if_pos he2]

theorem product_attains_minimum {n : ℕ} (j c e : ℕ) (P Q : Poly n)
    (hp : minimumDegree j c P) (hq : minimumDegree j e Q)
    (hc : ∃ d,MvPolynomial.coeff d P≠0 ∧ prefixDegree j d=c)
    (he : ∃ d,MvPolynomial.coeff d Q≠0 ∧ prefixDegree j d=e) :
    ∃ d,MvPolynomial.coeff d (P*Q)≠0 ∧ prefixDegree j d=c+e := by
  classical
  have hP : homogeneousAt j c P≠0 := by
    intro hz
    obtain ⟨d,hd,hdc⟩ := hc
    have hh := coeff_homogeneousAt j c P d
    rw [if_pos hdc,hz,MvPolynomial.coeff_zero] at hh
    exact hd hh.symm
  have hQ : homogeneousAt j e Q≠0 := by
    intro hz
    obtain ⟨d,hd,hde⟩ := he
    have hh := coeff_homogeneousAt j e Q d
    rw [if_pos hde,hz,MvPolynomial.coeff_zero] at hh
    exact hd hh.symm
  obtain ⟨d,hd⟩ := exists_nonzero_coeff _ (mul_ne_zero hP hQ)
  have hdeg : prefixDegree j d=c+e := by
    by_cases hneg : prefixDegree j d=c+e
    · exact hneg
    exfalso
    apply hd
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro v hv
    have hv' : v.1+v.2=d := Finset.mem_antidiagonal.mp hv
    rw [coeff_homogeneousAt,coeff_homogeneousAt]
    by_cases h1 : prefixDegree j v.1=c
    · by_cases h2 : prefixDegree j v.2=e
      · exfalso
        apply hneg
        rw [← hv',prefixDegree_add,h1,h2]
      · simp [h2]
    · simp [h1]
  refine ⟨d,?_,hdeg⟩
  rw [coeff_product_minimum j c e P Q hp hq d hdeg]
  exact hd

theorem quotient_minimumDegree {n : ℕ} (j B e : ℕ) (P Q : Poly n)
    (hP : P≠0) (hprod : minimumDegree j B (P*Q))
    (hQ : minimumDegree j e Q)
    (he : ∃ d,MvPolynomial.coeff d Q≠0 ∧ prefixDegree j d=e) :
    minimumDegree j (B-e) P := by
  obtain ⟨c,hc,hatt⟩ := attained_minimumDegree j P hP
  obtain ⟨d,hd,hdg⟩ := product_attains_minimum j c e P Q hc hQ hatt he
  have hmin := hprod d hd
  rw [hdg] at hmin
  intro a ha
  have hh := hc a ha
  omega

end FQHEResearch.JainPrefixQuotient
