import FQHEResearch.JainA02Eq15Product
import FQHEResearch.JainA02SaturationConstant
import FQHEResearch.JainA02CollapseDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02DegreeBudget
open FQHEResearch.JainA02SaturationConstant

/-- Exact degree additivity transported to any finite,
nonempty label type through a true relabeling equivalence. -/
theorem generic_degree_mul {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (i : I) (P Q : MvPolynomial I K) (hP : P≠0) (hQ : Q≠0) :
    MvPolynomial.degreeOf i (P*Q)=MvPolynomial.degreeOf i P+MvPolynomial.degreeOf i Q := by
  classical
  have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  let m:=Fintype.card I-1
  let e : I≃Fin (m+1) := (Fintype.equivFin I).trans (Fin.castOrderIso (by dsimp [m]; omega)).toEquiv
  let E := MvPolynomial.renameEquiv K e
  have hdeg (F : MvPolynomial I K) :
      MvPolynomial.degreeOf (e i) (E F)=MvPolynomial.degreeOf i F := by
    exact MvPolynomial.degreeOf_rename_of_injective e.injective i
  have hEn (F : MvPolynomial I K) (hf : F≠0) : E F≠0 :=
    fun hz=>hf (E.injective (by simpa using hz))
  rw [← hdeg,← hdeg,← hdeg,map_mul,degree_mul_exact _ _ _ (hEn P hP) (hEn Q hQ)]

theorem generic_difference_degree {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (i a b : I) (hne : a≠b) :
    MvPolynomial.degreeOf i (MvPolynomial.X b-MvPolynomial.X a : MvPolynomial I K)=
      if i=a∨i=b then 1 else 0 := by
  classical
  have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  let m:=Fintype.card I-1
  let e : I≃Fin (m+1) := (Fintype.equivFin I).trans (Fin.castOrderIso (by dsimp [m]; omega)).toEquiv
  let E := MvPolynomial.renameEquiv K e
  have hdeg : MvPolynomial.degreeOf (e i) (MvPolynomial.rename e (MvPolynomial.X b-MvPolynomial.X a : MvPolynomial I K))=
      MvPolynomial.degreeOf i (MvPolynomial.X b-MvPolynomial.X a : MvPolynomial I K) :=
    MvPolynomial.degreeOf_rename_of_injective e.injective i
  rw [← hdeg,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_X]
  simpa [FQHEResearch.JainDifferencePrime.difference] using
    difference_degree (K:=K) (e i) (e a) (e b) (e.injective.ne hne)

theorem generic_pow_degree {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    [NoZeroDivisors (MvPolynomial I K)] (i : I) (P : MvPolynomial I K) (hP : P≠0) (k : ℕ) :
    MvPolynomial.degreeOf i (P^k)=k*MvPolynomial.degreeOf i P := by
  induction k with
  | zero=>
    rw [pow_zero,zero_mul,show (1 : MvPolynomial I K)=C (1:K) from (map_one (C : K→+*MvPolynomial I K)).symm,MvPolynomial.degreeOf_C]
  | succ k ih=> rw [pow_succ,generic_degree_mul i _ _ (pow_ne_zero _ hP) hP,ih,Nat.succ_mul]

/-- Exact incidence weighted degree of complete Eq15 factor.
All group powers, including zero exponents for empty labels,
appear explicitly and no factor degree is estimated loosely. -/
theorem Eq15_incidence_degree {k s : ℕ} (g : Fin k→Fin k) (i : Fin k⊕Fin s) :
    MvPolynomial.degreeOf i (Eq15Factor (s:=s) g)=
      ∑ e : GroupEdge k s,if i=(endpoints e).1∨i=(endpoints e).2 then groupPower g e else 0 := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  have hn (e : GroupEdge k s) : groupDifference e≠0 :=
    (generic_diff_prime _ _ (endpoint_ne e)).ne_zero
  unfold Eq15Factor
  have he (T : Finset (GroupEdge k s)) :
      MvPolynomial.degreeOf i (∏ e∈T,groupDifference e^(groupPower g e))=
      ∑ e∈T,if i=(endpoints e).1∨i=(endpoints e).2 then groupPower g e else 0 := by
    induction T using Finset.induction_on with
    | empty=>
      rw [Finset.prod_empty,Finset.sum_empty,show (1 : RPoly k s)=C (1:ℂ) from (map_one (C : ℂ→+*RPoly k s)).symm,MvPolynomial.degreeOf_C]
    | @insert e T he ih =>
      rw [Finset.prod_insert he,Finset.sum_insert he,generic_degree_mul i _ _
        (pow_ne_zero _ (hn e)) (Finset.prod_ne_zero_iff.mpr (fun e _=>pow_ne_zero _ (hn e))),
        generic_pow_degree i _ (hn e),ih]
      unfold groupDifference
      rw [generic_difference_degree i _ _ (endpoint_ne e)]
      split_ifs <;> simp
  exact he Finset.univ

/-- Sum of all active group sizes is exactly total k centers. -/
theorem size_sum (k : ℕ) (g : Fin k→Fin k) : (∑ a,size g a)=k := by
  classical
  unfold size fiber
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have he (i : Fin k) : (∑ a : Fin k,if g i=a then 1 else 0)=1 := by
    rw [Finset.sum_eq_single (g i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · exact fun h=>False.elim (h (Finset.mem_univ _))
  simp_rw [he]
  simp

noncomputable def active {k : ℕ} (g : Fin k→Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun a=>0<size g a)

theorem active_size_sum {k : ℕ} (g : Fin k→Fin k) :
    (∑ a∈active g,size g a)=k := by
  classical
  conv_rhs => rw [← size_sum k g]
  unfold active
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : 0<size g a
  · simp [h]
  · have hz : size g a=0 := by omega
    simp [h,hz]

theorem singleton_degree_sum {k : ℕ} (g : Fin k→Fin k) :
    (∑ a,(size g a-1))=k-(active g).card := by
  classical
  have he : (∑ a,(size g a-1))=(∑ a∈active g,(size g a-1)) := by
    unfold active
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0<size g a <;> simp [h] <;> omega
  rw [he]
  have hh : (∑ a∈active g,(size g a-1))+(active g).card=k := by
    conv_rhs => rw [← active_size_sum g]
    calc
      _ = (∑ a∈active g,(size g a-1))+(∑ _a∈active g,1) := by simp
      _ = ∑ a∈active g,(size g a-1+1) := by rw [Finset.sum_add_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        have hp := (Finset.mem_filter.mp ha).2
        omega
  omega

/-- Literal singleton coordinate degree of Eq15 factor;
only mixed edges with the selected singleton contribute. -/
theorem Eq15_singleton_degree {k s : ℕ} (g : Fin k→Fin k) (t : Fin s) :
    MvPolynomial.degreeOf (Sum.inr t) (Eq15Factor (s:=s) g)=k-(active g).card := by
  rw [Eq15_incidence_degree,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [endpoints,Sum.inr_ne_inl,Sum.inr.injEq,false_or,or_false,if_false,Finset.sum_const_zero,zero_add,groupPower]
  have he (a : Fin k) : (∑ u : Fin s,if t=u then size g a-1 else 0)=size g a-1 := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · exact fun h=>False.elim (h (Finset.mem_univ _))
  simp_rw [he]
  exact singleton_degree_sum g

end FQHEResearch.JainA02Eq15Degree
