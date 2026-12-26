import FQHEResearch.JainA02SaturationConstant
import FQHEResearch.JainA02CollapseDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02IncidentDegree
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02DegreeBudget
open FQHEResearch.JainA02SaturationConstant
open FQHEResearch.JainA02CollapseDegree

/-- Every incident unordered ordered-edge corresponds to
exactly one other vertex. The direction is fixed by the
actual ordered particle labels, not counted twice. -/
def incidentEquiv {m : ℕ} (i : Fin (m+1)) :
    {e : Edge m // i=e.val.1∨i=e.val.2} ≃ {j : Fin (m+1)//j≠i} where
  toFun e := if h : i=e.val.val.1 then
    ⟨e.val.val.2,by intro he; have hh:=e.val.prop; rw [← h,he] at hh; omega⟩
    else ⟨e.val.val.1,Ne.symm h⟩
  invFun j := if h : i.val<j.val.val then
    ⟨⟨(i,j.val),h⟩,Or.inl rfl⟩
    else ⟨⟨(j.val,i),by
      have hn : j.val.val≠i.val := fun h=>j.prop (Fin.ext h)
      change (j.val.val < i.val)
      omega⟩,Or.inr rfl⟩
  left_inv e := by
    by_cases h : i=e.val.val.1
    · have hl : i.val<e.val.val.2.val := lt_of_eq_of_lt (congrArg Fin.val h) e.val.prop
      simp only [dif_pos h,dif_pos hl]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h rfl
    · have he := e.prop.resolve_left h
      have hh : ¬i.val<e.val.val.1.val := by
        have hp : e.val.val.1.val<e.val.val.2.val:=e.val.prop
        have he' := congrArg Fin.val he
        omega
      simp only [dif_neg h,dif_neg hh]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl he
  right_inv j := by
    by_cases h : i.val<j.val.val
    · simp [h]
    · simp [h,j.prop,Ne.symm j.prop]

theorem degree_count_eq14 (m k : ℕ) (hk : k≤m+1) (i : Fin (m+1)) :
    MvPolynomial.degreeOf i (Eq14Factor m k)=
      if i.val<k then 6*(k-1)+2*(m+1-k) else 2*m := by
  classical
  rw [Eq14_factor_degree]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun e : Edge m=>i=e.val.1∨i=e.val.2)
    (Finset.univ.filter _) (by intro e; simp) (Eq14Power k)]
  rw [← (incidentEquiv i).symm.sum_comp]
  have he (j : {j : Fin (m+1)//j≠i}) :
      Eq14Power k ((incidentEquiv i).symm j).val=
        if i.val<k ∧ j.val.val<k then 6 else 2 := by
    by_cases h : i < j.val
    · by_cases hj : j.val.val < k
      · have hi : i.val < k := lt_trans (show i.val < j.val.val from h) hj
        simp [incidentEquiv,Eq14Power,h,hj,hi]
      · simp [incidentEquiv,Eq14Power,h,hj]
    · by_cases hi : i.val < k
      · have hn : ¬ i.val < j.val.val := h
        have hj : j.val.val < k := by omega
        simp [incidentEquiv,Eq14Power,h,hi,hj]
      · simp [incidentEquiv,Eq14Power,h,hi]
  simp_rw [he]
  by_cases hi : i.val<k
  · simp only [hi,true_and,if_pos rfl]
    have hp : ((Finset.univ.filter (fun j : {j : Fin (m+1)//j≠i}=>j.val.val<k)).card)=k-1 := by
      let e : {j : {j : Fin (m+1)//j≠i}//j.val.val<k} ≃ {j : Fin k // j≠⟨i.val,hi⟩} :=
        ⟨fun j=>⟨⟨j.val.val.val,j.prop⟩,fun h=>j.val.prop (Fin.ext (congrArg (fun x : Fin k=>x.val) h))⟩,
         fun j=>⟨⟨⟨j.val.val,by have hh:=j.val.isLt; omega⟩,
            fun h=>j.prop (Fin.ext (congrArg (fun x : Fin (m+1)=>x.val) h))⟩,j.val.isLt⟩,
         by intro j; apply Subtype.ext; apply Subtype.ext; rfl,
         by intro j; apply Subtype.ext; rfl⟩
      have hc := Fintype.card_congr e
      have hz : Fintype.card {j : Fin k // j≠⟨i.val,hi⟩}=k-1 := by simp
      rw [hz] at hc
      simpa only [Fintype.card_subtype] using hc
    have hs : (Finset.univ : Finset {j : Fin (m+1)//j≠i}).card=m := by simp
    have heq : ∑ j : {j : Fin (m+1)//j≠i},(if j.val.val<k then 6 else 2)=
        6*(k-1)+2*(m+1-k) := by
      have he' (j : {j : Fin (m+1)//j≠i}) : (if j.val.val<k then (6:ℕ) else 2) =
          2 + (if j.val.val<k then 4 else 0) := by split_ifs <;> decide
      have hc2 : (∑ _j : {j : Fin (m+1)//j≠i}, (2:ℕ)) = 2*m := by
        rw [Finset.sum_const]
        simp [Nat.mul_comm]
      have hc4 : (∑ _j ∈ Finset.univ.filter (fun j : {j : Fin (m+1)//j≠i}=>j.val.val<k), (4:ℕ))=4*(k-1) := by
        rw [Finset.sum_const,hp]
        simp [Nat.mul_comm]
      simp_rw [he']
      rw [Finset.sum_add_distrib,← Finset.sum_filter,hc2,hc4]
      omega
    exact heq
  · simp [hi,Nat.mul_comm]

/-- Both literal Eq14 residual degree bounds after actual
factorization, using degree additivity and exact incident count. -/
theorem Eq14_residual_degree (n k h m : ℕ) (hn : n=k+h) (hm : m+1=k+2*h)
    (hk : 1≤k) (P₀ T : MvPolynomial (Fin (m+1)) ℂ)
    (hP : P₀≠0) (hF : P₀=Eq14Factor m k*T)
    (hB : ∀ (i : Fin (m+1)),MvPolynomial.degreeOf i P₀≤(if i.val<k then 6*n-6 else 3*n-3)) :
    (∀ i,i.val<k→MvPolynomial.degreeOf i T≤2*h) ∧
    (∀ i,¬i.val<k→h+1≤k ∧ MvPolynomial.degreeOf i T≤k-h-1) := by
  have hD : Eq14Factor m k≠0 := by intro hz; apply hP; rw [hF,hz,zero_mul]
  have hT : T≠0 := by intro hz; apply hP; rw [hF,hz,mul_zero]
  have he (i : Fin (m+1)) := degree_mul_exact i (Eq14Factor m k) T hD hT
  constructor
  · intro i hi
    have hh := hB i
    rw [hF,he i,degree_count_eq14 m k (by omega),if_pos hi,if_pos hi] at hh
    apply residual_center_budget n k h _ hn hk
    rw [show m+1-k=2*h by omega] at hh
    omega
  · intro i hi
    have hpos : 0<h := by have hi' := i.isLt; omega
    have hh := hB i
    rw [hF,he i,degree_count_eq14 m k (by omega),if_neg hi,if_neg hi] at hh
    apply residual_singleton_budget n k h _ hn hpos
    omega

end FQHEResearch.JainA02IncidentDegree
