import FQHEResearch.JainActualQuotientExtrema

open scoped BigOperators
namespace FQHEResearch.JainSixLeadingProduct
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient

/-- Exact equality of extremal homogeneous components of a
product for a SINGLE additive grading. Existing all-prefix
leading extraction is not sufficient for arbitrary spectators;
this lemma reuses actual coeff_product_extreme at one grade. -/
theorem component_mul_min {n : ℕ} (D : Exponent n→ℕ)
    (hadd : ∀ a b,D (a+b)=D a+D b) (c e : ℕ)
    (P Q : Poly n) (hp : degreeBound D false c P) (hq : degreeBound D false e Q) :
    component D (c+e) (P*Q)=component D c P*component D e Q := by
  classical
  ext d
  rw [coeff_component]
  by_cases hd : D d=c+e
  · rw [if_pos hd]
    exact coeff_product_extreme D hadd false c e P Q hp hq d hd
  · rw [if_neg hd,MvPolynomial.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have hv' : v.1+v.2=d := Finset.mem_antidiagonal.mp hv
    rw [coeff_component,coeff_component]
    by_cases ha : D v.1=c
    · by_cases hb : D v.2=e
      · exfalso
        exact hd (by rw [← hv',hadd,ha,hb])
      · simp [hb]
    · simp [ha]

theorem component_one {n : ℕ} (D : Exponent n→ℕ) (h0 : D 0=0) :
    component D 0 (1 : Poly n)=1 := by
  classical
  ext d
  rw [coeff_component]
  by_cases hd : d=0
  · subst d
    simp [h0]
  · simp [MvPolynomial.coeff_one,hd,Ne.symm hd]

theorem component_pow_min {n : ℕ} (D : Exponent n→ℕ)
    (hadd : ∀ a b,D (a+b)=D a+D b) (h0 : D 0=0)
    (c k : ℕ) (P : Poly n) (hP : exactBound D false c P) :
    component D (k*c) (P^k)=(component D c P)^k := by
  induction k with
  | zero => simp [component_one D h0]
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,
      component_mul_min D hadd (k*c) c (P^k) P
        (exactBound_pow_grade D hadd h0 false c k P hP).1 hP.1,ih,pow_succ]

/-- True first-six component of the full native projected
polynomial splits into the first-six minimum component of the
Vandermonde power and the first-six minimum component of the
actual residual quotient, independent of all other prefix
degrees. The exact residual bound 24 is at q=1, shifted. -/
theorem six_native_component_quotient (n q : ℕ) (hn : 3≤n) (hq : 0<q)
    (Q : Poly n) (hQ : Q≠0)
    (hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q) :
    component (orderedDegree 6) (15*q+9)
      (shiftedProjectedPolynomial n q (physicalM n q))=
      (component (orderedDegree 6) 15 (orderedVandermonde n))^(q-1)*
        component (orderedDegree 6) 24 Q := by
  have hv := orderedVander_odd_even_minimum n 1 6 (by omega)
  have hv' : exactBound (orderedDegree 6) false 15 (orderedVandermonde n) := by
    simpa [Finset.sum_range_succ] using hv
  have hQmin := actual_residual_ordered_min n q hq Q hQ hdiv 6 (by omega)
  have hmin : degreeBound (orderedDegree 6) false 24 Q := by
    simpa [FQHEResearch.JainActualSubsetDegree.subsetMinimum,Finset.sum_range_succ,
      FQHEResearch.JainRowSaturation.shiftedRow] using hQmin
  have hh : 15*q+9=(q-1)*15+24 := by omega
  rw [hdiv,hh,component_mul_min _ (orderedDegree_add 6) _ _ _ _
    (exactBound_pow_grade (orderedDegree 6) (orderedDegree_add 6)
      (by simp [orderedDegree]) false 15 (q-1) (orderedVandermonde n) hv').1 hmin]
  rw [component_pow_min _ (orderedDegree_add 6) (by simp [orderedDegree]) 15 (q-1) _ hv']

/-- For any target p the SAME residual component controls its
six-body leading term after common remultiplication. Exact
minimum degree is 15p+9 shifted (=15p+3 ordinary). -/
theorem six_target_component_quotient (n p q : ℕ) (hn : 3≤n) (hp : 0<p) (hq : 0<q)
    (Q : Poly n) (hQ : Q≠0)
    (hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q) :
    component (orderedDegree 6) (15*p+9) ((orderedVandermonde n)^(p-1)*Q)=
      (component (orderedDegree 6) 15 (orderedVandermonde n))^(p-1)*
        component (orderedDegree 6) 24 Q := by
  have hv := orderedVander_odd_even_minimum n 1 6 (by omega)
  have hv' : exactBound (orderedDegree 6) false 15 (orderedVandermonde n) := by
    simpa [Finset.sum_range_succ] using hv
  have hQmin := actual_residual_ordered_min n q hq Q hQ hdiv 6 (by omega)
  have hmin : degreeBound (orderedDegree 6) false 24 Q := by
    simpa [FQHEResearch.JainActualSubsetDegree.subsetMinimum,Finset.sum_range_succ,
      FQHEResearch.JainRowSaturation.shiftedRow] using hQmin
  have hh : 15*p+9=(p-1)*15+24 := by omega
  rw [hh,component_mul_min _ (orderedDegree_add 6) _ _ _ _
    (exactBound_pow_grade (orderedDegree 6) (orderedDegree_add 6)
      (by simp [orderedDegree]) false 15 (p-1) (orderedVandermonde n) hv').1 hmin]
  rw [component_pow_min _ (orderedDegree_add 6) (by simp [orderedDegree]) 15 (p-1) _ hv']

end FQHEResearch.JainSixLeadingProduct
