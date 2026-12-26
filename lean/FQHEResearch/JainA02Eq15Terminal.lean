import FQHEResearch.JainA02Eq15CenterBudget

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq15Terminal
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02Eq15CenterBudget
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupingShiftBridge

/-- Numerical shape from the exact actual active-label degree
budget, avoiding an ordering-dependent representation. -/
theorem active_terminal_shape {k h : ℕ} (g : Fin k→Fin k)
    (hlo : h+1≤(active g).card)
    (hbudget : ∀ a∈active g,(∑ j∈(active g).erase a,min (size g a) (size g j))≤h) :
    (active g).card=h+1 ∧
    (∀ a b,a∈active g→b∈active g→a≠b→min (size g a) (size g b)=1) ∧
    ∃ a∈active g,size g a=k-h ∧ ∀ b∈active g,b≠a→size g b=1 := by
  classical
  have hne : (active g).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hne
  have hcard_le : (active g).card-1≤h := by
    have hh : (active g).card-1≤∑ j∈(active g).erase a,min (size g a) (size g j) := by
      rw [← Finset.card_erase_of_mem ha]
      calc
        _ = ∑ _j∈(active g).erase a,1 := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          exact le_min (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    exact le_trans hh (hbudget a ha)
  have hcard : (active g).card=h+1 := by omega
  have hp (i j : Fin k) (hi : i∈active g) (hj : j∈active g) (hne : i≠j) :
      min (size g i) (size g j)=1 := by
    have hj' := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
    have hsum := Finset.sum_erase_add (s:=(active g).erase i)
      (f:=fun x=>min (size g i) (size g x)) hj'
    dsimp only at hsum
    have hrest : h-1≤∑ x∈((active g).erase i).erase j,min (size g i) (size g x) := by
      have hc : (((active g).erase i).erase j).card=h-1 := by
        rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,hcard]
        omega
      calc
        h-1 = ∑ _x∈((active g).erase i).erase j,1 := by simp [hc]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
          exact le_min (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hx').2
    have hb := hbudget i hi
    have hp' : 1≤min (size g i) (size g j) :=
      le_min (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hpos : 0<h := by
      have h' := Finset.card_pos.mpr ⟨j,hj'⟩
      rw [Finset.card_erase_of_mem hi,hcard] at h'
      omega
    omega
  obtain ⟨i,hi,hi'⟩ : ∃ i∈active g,∀ j∈active g,j≠i→size g j=1 := by
    by_cases h : ∃ i∈active g,1<size g i
    · obtain ⟨i,hi,hs⟩ := h
      refine ⟨i,hi,?_⟩
      intro j hj hji
      have he := hp i j hi hj hji.symm
      have hj' := (Finset.mem_filter.mp hj).2
      omega
    · refine ⟨a,ha,?_⟩
      intro j hj _
      have hn : ¬1<size g j := fun hn=>h ⟨j,hj,hn⟩
      have hj' := (Finset.mem_filter.mp hj).2
      omega
  have hs := active_size_sum g
  have he := Finset.sum_erase_add (s:=active g) (f:=size g) hi
  have hsum : (∑ j∈(active g).erase i,size g j)=h := by
    calc
      _ = ∑ _j∈(active g).erase i,1 := Finset.sum_congr rfl
        (fun j hj=>hi' j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      _ = h := by simp [Finset.card_erase_of_mem hi,hcard]
  exact ⟨hcard,hp,⟨i,hi,by omega,hi'⟩⟩

/-- Actual terminal grouping quotient is constant: the
center degree budget is saturated on active groups and
zero on inactive labels, singleton budget also saturated.
This derives the one-dimensional image for the unique
maximal partition, not merely a candidate shape. -/
theorem Eq15_terminal_scalar {k h : ℕ} (g : Fin k→Fin k)
    (P Q : RPoly k (2*h)) (hP : P≠0) (hQ : P=Eq15Factor g*Q)
    (hc : ∀ i : Fin k,MvPolynomial.degreeOf (Sum.inl i) P≤2*h*size g i)
    (hz : ∀ t : Fin (2*h),MvPolynomial.degreeOf (Sum.inr t) P≤k-h-1)
    (hh : 0<h) (hk : h+1≤k) :
    ((active g).card=h+1 ∧ ∃ a∈active g,size g a=k-h ∧
      ∀ b∈active g,b≠a→size g b=1) ∧
    ∃ c : ℂ,c≠0 ∧ P=MvPolynomial.C c*Eq15Factor g := by
  classical
  have hG : Eq15Factor (s:=2*h) g≠0 := by intro hz; apply hP; rw [hQ,hz,zero_mul]
  have hT : Q≠0 := by intro hz; apply hP; rw [hQ,hz,mul_zero]
  obtain ⟨hlo,hbudget⟩ := actual_group_budgets g P Q hP hQ hc hz hh hk
  obtain ⟨hcard,hmin,hshape⟩ := active_terminal_shape g hlo hbudget
  refine ⟨⟨hcard,hshape⟩,?_⟩
  have hzero (i : Fin k⊕Fin (2*h)) : MvPolynomial.degreeOf i Q=0 := by
    cases i with
    | inr t =>
      have he := hz t
      rw [hQ,generic_degree_mul _ _ _ hG hT,Eq15_singleton_degree,hcard] at he
      omega
    | inl a =>
      have he := hc a
      rw [hQ,generic_degree_mul _ _ _ hG hT,Eq15_center_degree,center_min_active_sum] at he
      by_cases ha : a∈active g
      · have hsum : (∑ j∈(active g).erase a,min (size g a) (size g j))=h := by
          calc
            _ = ∑ _j∈(active g).erase a,1 := Finset.sum_congr rfl
              (fun j hj=>hmin a j ha (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm)
            _ = h := by simp [Finset.card_erase_of_mem ha,hcard]
        rw [hsum] at he
        have hp:= (Finset.mem_filter.mp ha).2
        have h1 : size g a-1+1=size g a := by omega
        have hm := congrArg (fun x : ℕ=>2*h*x) h1
        change 2*h*(size g a-1+1)=2*h*size g a at hm
        rw [Nat.mul_add,Nat.mul_one] at hm
        omega
      · have h0 : size g a=0 := by
          by_contra hn
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hn⟩)
        rw [h0,mul_zero] at he
        omega
  have hconst : Q=MvPolynomial.C (MvPolynomial.coeff 0 Q) := by
    ext d
    by_cases hd : d=0
    · subst d; simp
    · have hz' : MvPolynomial.coeff d Q=0 := by
        by_contra hn
        have hmem := MvPolynomial.mem_support_iff.mpr hn
        apply hd
        ext i
        have he := MvPolynomial.monomial_le_degreeOf i hmem
        rw [hzero] at he
        simp
        omega
      simp [hz',hd,Ne.symm hd,MvPolynomial.coeff_C]
  let c := MvPolynomial.coeff 0 Q
  have hcn : c≠0 := by intro hz; apply hT; rw [hconst,show MvPolynomial.coeff 0 Q=0 from hz,map_zero]
  refine ⟨c,hcn,?_⟩
  rw [hQ,hconst]
  exact mul_comm _ _

end FQHEResearch.JainA02Eq15Terminal
