import FQHEResearch.JainA02Eq14Symmetry
import FQHEResearch.JainA02Eq15CenterBudget

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02CompactEq14Degree
open FQHEResearch.JainA02CompactEq14
open FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02Eq15CenterBudget
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02DegreeBudget

/-- Actual incidence-weight degree formula for the complete
Eq14 factor in the compact physical coordinates. -/
theorem Eq14_compact_incidence {k s : ℕ} (i : Fin k⊕Fin s) :
    MvPolynomial.degreeOf i (Eq14GroupedFactor k s)=
      ∑ e : Edge14 k s,if i=(endpoints14 e).1∨i=(endpoints14 e).2 then power14 e else 0 := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  have hn (e : Edge14 k s) : difference14 e≠0 :=
    (generic_diff_prime _ _ (endpoints14_ne e)).ne_zero
  have he : (∏ e : Edge14 k s,difference14 e^(power14 e))=Eq14GroupedFactor k s := by
    unfold Eq14GroupedFactor
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp [difference14,power14,endpoints14,endpoints]
  rw [← he]
  have h (T : Finset (Edge14 k s)) :
      MvPolynomial.degreeOf i (∏ e∈T,difference14 e^(power14 e))=
      ∑ e∈T,if i=(endpoints14 e).1∨i=(endpoints14 e).2 then power14 e else 0 := by
    induction T using Finset.induction_on with
    | empty=>
      rw [Finset.prod_empty,Finset.sum_empty,show (1 : RPoly k s)=C (1:ℂ) from (map_one (C : ℂ→+*RPoly k s)).symm,MvPolynomial.degreeOf_C]
    | @insert e T he ih =>
      rw [Finset.prod_insert he,Finset.sum_insert he,generic_degree_mul i _ _
        (pow_ne_zero _ (hn e)) (Finset.prod_ne_zero_iff.mpr (fun e _=>pow_ne_zero _ (hn e))),
        generic_pow_degree i _ (hn e),ih]
      unfold difference14
      rw [generic_difference_degree i _ _ (endpoints14_ne e)]
      split_ifs <;> simp
  exact h Finset.univ

theorem center_incidence_const {k : ℕ} (i : Fin k) (c : ℕ) :
    (∑ e : CenterEdge k,if i=e.val.1∨i=e.val.2 then c else 0)=c*(k-1) := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun e : CenterEdge k=>i=e.val.1∨i=e.val.2)
    (Finset.univ.filter _) (by intro e; simp)]
  rw [← (centerIncidentEquiv i).symm.sum_comp]
  simp [Nat.mul_comm]

theorem Eq14_center_exact_degree {k s : ℕ} (i : Fin k) :
    MvPolynomial.degreeOf (Sum.inl i) (Eq14GroupedFactor k s)=6*(k-1)+2*s := by
  rw [Eq14_compact_incidence,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [endpoints14,endpoints,power14,Sum.inl.injEq,Sum.inl_ne_inr,false_or,or_false,if_false,
    Finset.sum_const_zero,add_zero]
  rw [center_incidence_const]
  have hm : (∑ i' : Fin k,∑ _t : Fin s,if i=i' then 2 else 0)=2*s := by
    rw [Finset.sum_eq_single i]
    · simp [Nat.mul_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · exact fun h=>False.elim (h (Finset.mem_univ _))
  rw [hm]

theorem Eq14_singleton_exact_degree {k s : ℕ} (t : Fin s) :
    MvPolynomial.degreeOf (Sum.inr t) (Eq14GroupedFactor k s)=2*k+2*(s-1) := by
  rw [Eq14_compact_incidence,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [endpoints14,endpoints,power14,Sum.inr.injEq,Sum.inr_ne_inl,false_or,or_false,if_false,
    Finset.sum_const_zero,zero_add]
  rw [center_incidence_const]
  have he : (∑ u : Fin s,if t=u then 2 else 0)=2 := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · exact fun h=>False.elim (h (Finset.mem_univ _))
  simp_rw [he]
  simp [Nat.mul_comm]

/-- Actual Eq14 residual per-coordinate degree inequalities
after removal of literal known physical factor. -/
theorem compact_residual_bounds {n k h : ℕ} (hn : n=k+h) (hk : 1≤k)
    (P T : RPoly k (2*h)) (hP : P≠0) (hEq : P=Eq14GroupedFactor k (2*h)*T)
    (hc : ∀ i : Fin k,MvPolynomial.degreeOf (Sum.inl i) P≤6*n-6)
    (hs : ∀ t : Fin (2*h),MvPolynomial.degreeOf (Sum.inr t) P≤3*n-3) :
    (∀ i : Fin k,MvPolynomial.degreeOf (Sum.inl i) T≤2*h) ∧
    (∀ t : Fin (2*h),h+1≤k ∧ MvPolynomial.degreeOf (Sum.inr t) T≤k-h-1) := by
  have hG : Eq14GroupedFactor k (2*h)≠0 := by intro hz; apply hP; rw [hEq,hz,zero_mul]
  have hT : T≠0 := by intro hz; apply hP; rw [hEq,hz,mul_zero]
  constructor
  · intro i
    have he := hc i
    rw [hEq,generic_degree_mul _ _ _ hG hT,Eq14_center_exact_degree] at he
    apply residual_center_budget n k h _ hn hk
    omega
  · intro t
    have hh : 0<h := by have he:=t.isLt; omega
    have he := hs t
    rw [hEq,generic_degree_mul _ _ _ hG hT,Eq14_singleton_exact_degree] at he
    exact residual_singleton_budget n k h _ hn hh he

end FQHEResearch.JainA02CompactEq14Degree
