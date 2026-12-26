import FQHEResearch.JainAdditiveGrade
import FQHEResearch.JainVandermondeMinimum
import FQHEResearch.JainOrderedParticle

open scoped BigOperators
namespace FQHEResearch.JainOrderedGrades
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainVandermondeMinimum
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient

def orderedDegree {n : ℕ} (j : ℕ) (d : Exponent n) : ℕ :=
  ∑ c : Fin n × Bool,if exponentLabel c<j then d c else 0

theorem orderedDegree_add {n : ℕ} (j : ℕ) (d e : Exponent n) :
    orderedDegree j (d+e)=orderedDegree j d+orderedDegree j e := by
  unfold orderedDegree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : exponentLabel c<j <;> simp [h,Finsupp.add_apply]

theorem orderedDegree_single {n : ℕ} (j : ℕ) (i : Fin n × Bool) :
    orderedDegree j (Finsupp.single i 1)=if exponentLabel i<j then 1 else 0 := by
  classical
  unfold orderedDegree
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [Finsupp.single_eq_of_ne ha,Finsupp.single_eq_of_ne (Ne.symm ha)]
  · simp

theorem exactBound_one_grade {n : ℕ} (D : Exponent n → ℕ) (h0 : D 0=0) (upper : Bool) :
    exactBound D upper 0 (1 : Poly n) := by
  refine ⟨?_,⟨0,by simp,h0⟩⟩
  intro d hd
  by_cases he : d=0
  · subst d; simp [h0]
  · have hz : MvPolynomial.coeff d (1 : Poly n)=0 := by simp [he,Ne.symm he,MvPolynomial.coeff_one]
    exact (hd hz).elim

theorem exactBound_prod_grade {n : ℕ} {I : Type*} [DecidableEq I]
    (D : Exponent n → ℕ) (hadd : ∀ d e,D (d+e)=D d+D e) (h0 : D 0=0)
    (upper : Bool) (S : Finset I) (c : I → ℕ) (P : I → Poly n)
    (h : ∀ i∈S,exactBound D upper (c i) (P i)) :
    exactBound D upper (∑ i∈S,c i) (∏ i∈S,P i) := by
  induction S using Finset.induction_on with
  | empty => simpa using exactBound_one_grade D h0 upper
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    exact exactBound_mul D hadd upper _ _ _ _
      (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exactBound_pow_grade {n : ℕ} (D : Exponent n → ℕ)
    (hadd : ∀ d e,D (d+e)=D d+D e) (h0 : D 0=0)
    (upper : Bool) (c k : ℕ) (P : Poly n) (h : exactBound D upper c P) :
    exactBound D upper (k*c) (P^k) := by
  induction k with
  | zero => simpa using exactBound_one_grade D h0 upper
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact exactBound_mul D hadd upper _ _ _ _ ih h

/-- Actual two-term difference, minimum attained at later endpoint
for ordered prefix of any particle count (odd or even). -/
theorem ordered_difference_min {n : ℕ} (j : ℕ) (a b : Fin n × Bool)
    (hab : exponentLabel a<exponentLabel b) :
    exactBound (orderedDegree j) false (if exponentLabel b<j then 1 else 0)
      (difference a b) := by
  classical
  have hne : a≠b := fun h => (Nat.lt_irrefl _ (h ▸ hab))
  refine ⟨?_,⟨Finsupp.single b 1,?_,orderedDegree_single j b⟩⟩
  · intro d hd
    rw [difference_coeff] at hd
    simp only [Bool.false_eq_true,if_false]
    by_cases ht : d=Finsupp.single b 1
    · rw [ht,orderedDegree_single]
    · by_cases hf : d=Finsupp.single a 1
      · rw [hf,orderedDegree_single]
        split_ifs <;> omega
      · simp [ht,hf] at hd
  · rw [difference_coeff]
    simp [single_ne_of_ne b a (Ne.symm hne)]

theorem count_ordered_prefix (n j : ℕ) (hj : j≤2*n) :
    (∑ l : Fin (2*n),∑ _i : Fin l.val,if l.val<j then 1 else 0)=∑ i∈Finset.range j,i := by
  have hh (l : Fin (2*n)) :
      (∑ _i : Fin l.val,if l.val<j then 1 else 0)=if l.val<j then l.val else 0 := by split_ifs <;> simp
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if l<j then l else 0),← Finset.sum_filter]
  have he : (Finset.range (2*n)).filter (fun l=>l<j)=Finset.range j := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he]

/-- Actual Δ^k minimum for EVERY ordered particle prefix, including
the odd prefix needed to prove early-power bound of residual Q. -/
theorem orderedVander_odd_even_minimum (n k j : ℕ) (hj : j≤2*n) :
    exactBound (orderedDegree j) false (k*(∑ i∈Finset.range j,i))
      ((orderedVandermonde n)^k) := by
  apply exactBound_pow_grade _ (orderedDegree_add j) (by simp [orderedDegree])
  unfold orderedVandermonde
  rw [← count_ordered_prefix n j hj]
  apply exactBound_prod_grade _ (orderedDegree_add j) (by simp [orderedDegree])
  intro l _
  apply exactBound_prod_grade _ (orderedDegree_add j) (by simp [orderedDegree])
  intro i _
  let a := particleAt (Fin.castLE (Nat.le_of_lt l.isLt) i)
  let b := particleAt l
  have ha := congrArg Fin.val (particleIndex_at (Fin.castLE (Nat.le_of_lt l.isLt) i))
  have hb := congrArg Fin.val (particleIndex_at l)
  change exponentLabel a=i.val at ha
  change exponentLabel b=l.val at hb
  have he : exponentLabel a<exponentLabel b := by rw [ha,hb]; exact i.isLt
  change exactBound (orderedDegree j) false (if l.val<j then 1 else 0) (difference a b)
  simpa only [hb] using ordered_difference_min j a b he

end FQHEResearch.JainOrderedGrades
