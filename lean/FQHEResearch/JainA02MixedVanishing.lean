import FQHEResearch.JainA02GroupShift
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Div

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02MixedVanishing
open FQHEResearch.JainA02GroupShift
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Specialize exactly the two indicated centered variables
to zero, retaining all others as genuine independent variables. -/
noncomputable def killPair (i j : I) : MvPolynomial I R→+*MvPolynomial I R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun k=>if k=i∨k=j then 0 else MvPolynomial.X k)

theorem killPair_monomial (i j : I) (d : I→₀ℕ) (c : R) :
    killPair i j (MvPolynomial.monomial d c)=
      if d i=0 ∧ d j=0 then MvPolynomial.monomial d c else 0 := by
  classical
  unfold killPair
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
  · by_cases h : d i=0 ∧ d j=0
    · rw [if_pos h,MvPolynomial.monomial_eq,Finsupp.prod_fintype]
      · congr 1
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k=i∨k=j
        · rcases hk with rfl|rfl <;> simp [h]
        · simp [hk]
      · simp
    · rw [if_neg h]
      have hz : ∃ k : I,(k=i∨k=j) ∧ d k≠0 := by
        by_cases hi : d i=0
        · exact ⟨j,Or.inr rfl,fun hj=>h ⟨hi,hj⟩⟩
        · exact ⟨i,Or.inl rfl,hi⟩
      obtain ⟨k,hk,hkn⟩ := hz
      have hp : (∏ a : I,(if a=i∨a=j then 0 else MvPolynomial.X a : MvPolynomial I R)^d a)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp [hk,zero_pow hkn]
      rw [hp,mul_zero]
  · simp

theorem killPair_coeff (i j : I) (P : MvPolynomial I R) (d : I→₀ℕ)
    (hi : d i=0) (hj : d j=0) :
    MvPolynomial.coeff d (killPair i j P)=MvPolynomial.coeff d P := by
  classical
  have he : P=∑ e∈P.support,MvPolynomial.monomial e (MvPolynomial.coeff e P) := MvPolynomial.as_sum P
  nth_rewrite 1 [he]
  simp only [map_sum,MvPolynomial.coeff_sum,killPair_monomial]
  rw [Finset.sum_eq_single d]
  · simp [hi,hj,MvPolynomial.coeff_monomial]
  · intro e _ hne
    by_cases h : e i=0 ∧ e j=0 <;> simp [h,hne,Ne.symm hne,MvPolynomial.coeff_monomial]
  · intro hn
    have hz : MvPolynomial.coeff d P=0 := not_ne_iff.mp
      (fun h=>hn (MvPolynomial.mem_support_iff.mpr h))
    simp [hi,hj,hz]

/-- Actual three-way mixed condition after factoring Eq14:
when any two centered w variables simultaneously meet a chosen
singleton z, T vanishes. Therefore nonzero shifted monomials
omit at most one of the a group variables. -/
theorem no_two_omissions (P : MvPolynomial I R)
    (hP : ∀ i j,i≠j→killPair i j P=0)
    (d : I→₀ℕ) (hd : MvPolynomial.coeff d P≠0)
    (i j : I) (hi : d i=0) (hj : d j=0) : i=j := by
  by_contra hn
  have he := killPair_coeff i j P d hi hj
  rw [hP i j hn,MvPolynomial.coeff_zero] at he
  exact hd he.symm

/-- Every surviving monomial has at least a−1 variables and
thus total shifted degree ≥a−1, exactly the second Eq15 power. -/
theorem mixed_minimum_degree (P : MvPolynomial I R)
    (hP : ∀ i j,i≠j→killPair i j P=0)
    (d : I→₀ℕ) (hd : MvPolynomial.coeff d P≠0) :
    Fintype.card I-1≤total d := by
  classical
  have hc : (Finset.univ \ d.support).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' : d i=0 := Finsupp.not_mem_support_iff.mp (Finset.mem_sdiff.mp hi).2
    have hj' : d j=0 := Finsupp.not_mem_support_iff.mp (Finset.mem_sdiff.mp hj).2
    exact no_two_omissions P hP d hd i j hi' hj'
  have hs : (Finset.univ \ d.support).card+d.support.card=Fintype.card I := by
    rw [Finset.card_sdiff (Finset.subset_univ _)]
    have hh := Finset.card_le_card (Finset.subset_univ d.support)
    simp at hh ⊢
    omega
  have ht := support_card_le_total d
  omega

/-- The common group displacement polynomial has the required
actual zero of order a−1. No cancellation between omitted
monomials can introduce a lower-order term. -/
theorem mixed_common_shift_dvd (P : MvPolynomial I R)
    (hP : ∀ i j,i≠j→killPair i j P=0) :
    (Polynomial.X : Polynomial R)^(Fintype.card I-1)∣selectShift Finset.univ P := by
  classical
  apply Polynomial.X_pow_dvd_iff.mpr
  intro r hr
  rw [shift_coeff]
  apply Finset.sum_eq_zero
  intro d hd
  rw [if_neg]
  intro hh
  have hcoeff : MvPolynomial.coeff d P≠0 := MvPolynomial.mem_support_iff.mp hd
  have hmin := mixed_minimum_degree P hP d hcoeff
  omega

end FQHEResearch.JainA02MixedVanishing
