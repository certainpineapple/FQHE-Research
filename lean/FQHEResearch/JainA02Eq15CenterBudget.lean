import FQHEResearch.JainA02Eq15Degree
import FQHEResearch.JainA02IncidentDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq15CenterBudget
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02PartitionBudget

/-- Incident center edges counted exactly once, now on Fin k
rather than the earlier Eq14 mixed total label type. -/
def centerIncidentEquiv {k : ℕ} (i : Fin k) :
    {e : CenterEdge k//i=e.val.1∨i=e.val.2}≃{j : Fin k//j≠i} where
  toFun e:=if h : i=e.val.val.1 then
    ⟨e.val.val.2,by intro he; have hl:=e.val.prop; rw [← h,he] at hl; omega⟩
    else ⟨e.val.val.1,Ne.symm h⟩
  invFun j:=if h : i.val<j.val.val then
    ⟨⟨(i,j.val),h⟩,Or.inl rfl⟩
    else ⟨⟨(j.val,i),by
      have hn : j.val.val≠i.val:=fun h=>j.prop (Fin.ext h)
      change (j.val.val < i.val)
      omega⟩,Or.inr rfl⟩
  left_inv e:=by
    by_cases h : i=e.val.val.1
    · have hl : i.val<e.val.val.2.val := lt_of_eq_of_lt (congrArg Fin.val h) e.val.prop
      simp only [dif_pos h,dif_pos hl]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h rfl
    · have he:=e.prop.resolve_left h
      have hh : ¬i.val<e.val.val.1.val := by
        have hp : e.val.val.1.val<e.val.val.2.val:=e.val.prop
        have he' := congrArg Fin.val he
        omega
      simp only [dif_neg h,dif_neg hh]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl he
  right_inv j:=by
    by_cases h : i.val<j.val.val
    · simp [h]
    · simp [h,j.prop,Ne.symm j.prop]

theorem Eq15_center_degree {k s : ℕ} (g : Fin k→Fin k) (a : Fin k) :
    MvPolynomial.degreeOf (Sum.inl a) (Eq15Factor (s:=s) g)=
      2*(∑ j∈Finset.univ.erase a,min (size g a) (size g j))+s*(size g a-1) := by
  classical
  rw [Eq15_incidence_degree,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [endpoints,Sum.inl.injEq,Sum.inl_ne_inr,false_or,groupPower]
  have hc :
      (∑ e : CenterEdge k,if a=e.val.1∨a=e.val.2 then 2*min (size g e.val.1) (size g e.val.2) else 0)=
      2*(∑ j∈Finset.univ.erase a,min (size g a) (size g j)) := by
    rw [← Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_subtype (p:=fun e : CenterEdge k=>a=e.val.1∨a=e.val.2)
      (Finset.univ.filter _) (by intro e; simp)]
    rw [← (centerIncidentEquiv a).symm.sum_comp]
    rw [Finset.sum_subtype (p:=fun j : Fin k=>j≠a)
      (Finset.univ.erase a) (by intro j; simp)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : a < j.val <;> simp [centerIncidentEquiv,h,min_comm]
  rw [hc]
  have hm : (∑ i : Fin k,∑ t : Fin s,if a=i then size g i-1 else 0)=s*(size g a-1) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · exact fun h=>False.elim (h (Finset.mem_univ _))
  rw [hm]

theorem center_min_active_sum {k : ℕ} (g : Fin k→Fin k) (a : Fin k) :
    (∑ j∈Finset.univ.erase a,min (size g a) (size g j))=
      ∑ j∈(active g).erase a,min (size g a) (size g j) := by
  classical
  symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
  · intro j hj hnot
    have hz : size g j=0 := by
      by_contra h
      apply hnot
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero h⟩⟩
    simp [hz]

/-- Actual degree budgets imply the numerical shape
constraints on active groups. No rank restriction assumed.
The nonzero Eq15 factor is the actual prior product. -/
theorem actual_group_budgets {k h : ℕ} (g : Fin k→Fin k)
    (P Q : RPoly k (2*h)) (hP : P≠0) (hQ : P=Eq15Factor g*Q)
    (hc : ∀ i : Fin k,MvPolynomial.degreeOf (Sum.inl i) P≤2*h*size g i)
    (hz : ∀ t : Fin (2*h),MvPolynomial.degreeOf (Sum.inr t) P≤k-h-1)
    (hh : 0<h) (hk : h+1≤k) :
    h+1≤(active g).card ∧
    ∀ a∈active g,(∑ j∈(active g).erase a,min (size g a) (size g j))≤h := by
  classical
  have hG : Eq15Factor (s:=2*h) g≠0 := by intro hz; apply hP; rw [hQ,hz,zero_mul]
  have hT : Q≠0 := by intro hz; apply hP; rw [hQ,hz,mul_zero]
  have hks : (active g).card≤k := by
    have he := Finset.card_le_card (Finset.subset_univ (active g))
    simpa using he
  constructor
  · let t : Fin (2*h) := ⟨0,by omega⟩
    have he := hz t
    rw [hQ,generic_degree_mul _ _ _ hG hT,Eq15_singleton_degree] at he
    omega
  · intro a ha
    have hp : 0<size g a := (Finset.mem_filter.mp ha).2
    have he := hc a
    rw [hQ,generic_degree_mul _ _ _ hG hT,Eq15_center_degree] at he
    have hb : 2*(∑ j∈Finset.univ.erase a,min (size g a) (size g j))+
        2*h*(size g a-1)≤2*h*size g a := by omega
    rw [← center_min_active_sum]
    exact center_budget_cancel h (size g a) _ hp hb

end FQHEResearch.JainA02Eq15CenterBudget
