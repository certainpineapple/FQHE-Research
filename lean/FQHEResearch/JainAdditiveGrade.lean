import FQHEResearch.JainPrefixQuotient

open scoped BigOperators
namespace FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPrefixQuotient

/-- One-sided degree bound for any additive ℕ grading of actual
multivariate exponents. upper=false is a minimum, true maximum. -/
def degreeBound {n : ℕ} (D : Exponent n → ℕ) (upper : Bool) (c : ℕ) (P : Poly n) : Prop :=
  ∀ d,MvPolynomial.coeff d P≠0 → if upper then D d≤c else c≤D d

def exactBound {n : ℕ} (D : Exponent n → ℕ) (upper : Bool) (c : ℕ) (P : Poly n) : Prop :=
  degreeBound D upper c P ∧ ∃ d,MvPolynomial.coeff d P≠0 ∧ D d=c

noncomputable def component {n : ℕ} (D : Exponent n → ℕ) (c : ℕ) (P : Poly n) : Poly n :=
  ∑ d∈P.support,if D d=c then MvPolynomial.monomial d (MvPolynomial.coeff d P) else 0

theorem coeff_component {n : ℕ} (D : Exponent n → ℕ) (c : ℕ) (P : Poly n) (d : Exponent n) :
    MvPolynomial.coeff d (component D c P)=
      if D d=c then MvPolynomial.coeff d P else 0 := by
  classical
  unfold component
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d]
  · by_cases h : D d=c <;> simp [h,MvPolynomial.coeff_monomial]
  · intro e _ hed
    by_cases h : D e=c <;> simp [h,MvPolynomial.coeff_monomial,hed,Ne.symm hed]
  · intro hnot
    have hz : MvPolynomial.coeff d P=0 :=
      not_ne_iff.mp (fun h => hnot (MvPolynomial.mem_support_iff.mpr h))
    by_cases h : D d=c <;> simp [h,hz,MvPolynomial.coeff_monomial]

/-- Both minimum and maximum of any additive grade of a nonzero
actual finite polynomial are attained. -/
theorem attained_exactBound {n : ℕ} (D : Exponent n → ℕ) (upper : Bool) (P : Poly n) (hP : P≠0) :
    ∃ c,exactBound D upper c P := by
  classical
  obtain ⟨d,hd⟩ := exists_nonzero_coeff P hP
  let S := P.support.image D
  have hn : S.Nonempty := ⟨D d,Finset.mem_image.mpr ⟨d,MvPolynomial.mem_support_iff.mpr hd,rfl⟩⟩
  cases upper
  · let c := S.min' hn
    have hc : c∈S := Finset.min'_mem _ _
    obtain ⟨e,he,hec⟩ := Finset.mem_image.mp hc
    refine ⟨c,?_,⟨e,MvPolynomial.mem_support_iff.mp he,hec⟩⟩
    intro v hv
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v,MvPolynomial.mem_support_iff.mpr hv,rfl⟩)
  · let c := S.max' hn
    have hc : c∈S := Finset.max'_mem _ _
    obtain ⟨e,he,hec⟩ := Finset.mem_image.mp hc
    refine ⟨c,?_,⟨e,MvPolynomial.mem_support_iff.mp he,hec⟩⟩
    intro v hv
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v,MvPolynomial.mem_support_iff.mpr hv,rfl⟩)

theorem degreeBound_mul {n : ℕ} (D : Exponent n → ℕ)
    (hadd : ∀ d e,D (d+e)=D d+D e) (upper : Bool) (c e : ℕ) (P Q : Poly n)
    (hp : degreeBound D upper c P) (hq : degreeBound D upper e Q) :
    degreeBound D upper (c+e) (P*Q) := by
  classical
  intro d hd
  by_contra hn
  apply hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro v hv
  have he : v.1+v.2=d := Finset.mem_antidiagonal.mp hv
  by_cases hP : MvPolynomial.coeff v.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff v.2 Q=0
  · simp [hQ]
  have h1 := hp _ hP
  have h2 := hq _ hQ
  have hsum := hadd v.1 v.2
  rw [he] at hsum
  cases upper <;> simp at hn h1 h2 <;> omega

theorem coeff_product_extreme {n : ℕ} (D : Exponent n → ℕ)
    (hadd : ∀ d e,D (d+e)=D d+D e) (upper : Bool) (c e : ℕ) (P Q : Poly n)
    (hp : degreeBound D upper c P) (hq : degreeBound D upper e Q)
    (d : Exponent n) (hd : D d=c+e) :
    MvPolynomial.coeff d (P*Q)=
      MvPolynomial.coeff d (component D c P*component D e Q) := by
  classical
  rw [MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have he : v.1+v.2=d := Finset.mem_antidiagonal.mp hv
  rw [coeff_component,coeff_component]
  by_cases hP : MvPolynomial.coeff v.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff v.2 Q=0
  · simp [hQ]
  have h1 := hp _ hP
  have h2 := hq _ hQ
  have hsum := hadd v.1 v.2
  rw [he,hd] at hsum
  have hP' : D v.1=c := by cases upper <;> simp at h1 h2 <;> omega
  have hQ' : D v.2=e := by cases upper <;> simp at h1 h2 <;> omega
  rw [if_pos hP',if_pos hQ']

/-- Actual polynomial noncancellation at either extremal
homogeneous degree, by domain property. -/
theorem exactBound_mul {n : ℕ} (D : Exponent n → ℕ)
    (hadd : ∀ d e,D (d+e)=D d+D e) (upper : Bool) (c e : ℕ) (P Q : Poly n)
    (hp : exactBound D upper c P) (hq : exactBound D upper e Q) :
    exactBound D upper (c+e) (P*Q) := by
  classical
  refine ⟨degreeBound_mul D hadd upper c e P Q hp.1 hq.1,?_⟩
  have hnon (R : Poly n) (v : ℕ) (h : ∃ d,MvPolynomial.coeff d R≠0 ∧ D d=v) :
      component D v R≠0 := by
    intro hz
    obtain ⟨d,hd,he⟩ := h
    have hh := coeff_component D v R d
    rw [if_pos he,hz,MvPolynomial.coeff_zero] at hh
    exact hd hh.symm
  obtain ⟨d,hd⟩ := exists_nonzero_coeff _
    (mul_ne_zero (hnon P c hp.2) (hnon Q e hq.2))
  have hdeg : D d=c+e := by
    by_contra hn
    apply hd
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro v hv
    have he : v.1+v.2=d := Finset.mem_antidiagonal.mp hv
    rw [coeff_component,coeff_component]
    by_cases h1 : D v.1=c
    · by_cases h2 : D v.2=e
      · exfalso
        exact hn (by rw [← he,hadd,h1,h2])
      · simp [h2]
    · simp [h1]
  refine ⟨d,?_,hdeg⟩
  rw [coeff_product_extreme D hadd upper c e P Q hp.1 hq.1 d hdeg]
  exact hd

/-- General actual quotient lower or upper bound, by cancellation
of attained extremal grade. This is used for odd prefix minima
and maximum per-particle degree of actual residual Q. -/
theorem quotient_gradeBound {n : ℕ} (D : Exponent n → ℕ)
    (hadd : ∀ d e,D (d+e)=D d+D e) (upper : Bool) (B e : ℕ) (P Q : Poly n)
    (hP : P≠0) (hprod : degreeBound D upper B (P*Q))
    (hQ : exactBound D upper e Q) :
    degreeBound D upper (B-e) P := by
  obtain ⟨c,hc⟩ := attained_exactBound D upper P hP
  obtain ⟨d,hd,he⟩ := (exactBound_mul D hadd upper c e P Q hc hQ).2
  have hmin := hprod d hd
  rw [he] at hmin
  intro a ha
  have hh := hc.1 a ha
  cases upper <;> simp at hmin hh ⊢ <;> omega

end FQHEResearch.JainAdditiveGrade
