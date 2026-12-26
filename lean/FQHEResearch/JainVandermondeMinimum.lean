import FQHEResearch.JainPrefixQuotient
import FQHEResearch.JainOrderedParticle

open scoped BigOperators
namespace FQHEResearch.JainVandermondeMinimum
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPrefixQuotient
open FQHEResearch.JainOrderedParticle

def exactMinimum {n : ℕ} (j c : ℕ) (P : Poly n) : Prop :=
  minimumDegree j c P ∧ ∃ d,MvPolynomial.coeff d P≠0 ∧ prefixDegree j d=c

theorem minimumDegree_mul {n : ℕ} (j c e : ℕ) (P Q : Poly n)
    (hp : minimumDegree j c P) (hq : minimumDegree j e Q) :
    minimumDegree j (c+e) (P*Q) := by
  classical
  intro d hd
  by_contra hneg
  apply hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro v hv
  have hsum := Finset.mem_antidiagonal.mp hv
  by_cases hP : MvPolynomial.coeff v.1 P=0
  · simp [hP]
  by_cases hQ : MvPolynomial.coeff v.2 Q=0
  · simp [hQ]
  have h1 := hp _ hP
  have h2 := hq _ hQ
  have he := prefixDegree_add j v.1 v.2
  rw [hsum] at he
  omega

theorem exactMinimum_mul {n : ℕ} (j c e : ℕ) (P Q : Poly n)
    (hp : exactMinimum j c P) (hq : exactMinimum j e Q) :
    exactMinimum j (c+e) (P*Q) :=
  ⟨minimumDegree_mul j c e P Q hp.1 hq.1,
    product_attains_minimum j c e P Q hp.1 hq.1 hp.2 hq.2⟩

theorem exactMinimum_one {n : ℕ} (j : ℕ) :
    exactMinimum j 0 (1 : Poly n) := by
  refine ⟨fun d _ => Nat.zero_le _,⟨0,?_,?_⟩⟩
  · simp
  · simp [prefixDegree]

theorem exactMinimum_product {n : ℕ} {I : Type*} [DecidableEq I]
    (j : ℕ) (S : Finset I) (c : I → ℕ) (P : I → Poly n)
    (h : ∀ i∈S, exactMinimum j (c i) (P i)) :
    exactMinimum j (∑ i∈S,c i) (∏ i∈S,P i) := by
  induction S using Finset.induction_on with
  | empty => simpa using exactMinimum_one (n:=n) j
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    exact exactMinimum_mul j _ _ _ _
      (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem prefixDegree_single {n : ℕ} (j : ℕ) (i : Fin n × Bool) :
    prefixDegree j (Finsupp.single i 1)=if i.1.val<j then 1 else 0 := by
  classical
  unfold prefixDegree
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [Finsupp.single_eq_of_ne ha,Finsupp.single_eq_of_ne (Ne.symm ha)]
  · simp

noncomputable def difference {n : ℕ} (a b : Fin n × Bool) : Poly n :=
  MvPolynomial.X b-MvPolynomial.X a

theorem difference_coeff {n : ℕ} (a b : Fin n × Bool) (d : Exponent n) :
    MvPolynomial.coeff d (difference a b)=
      (if d=Finsupp.single b 1 then 1 else 0)-
      (if d=Finsupp.single a 1 then 1 else 0) := by
  simp [difference,MvPolynomial.coeff_sub,MvPolynomial.X,MvPolynomial.coeff_monomial,eq_comm]

theorem single_ne_of_ne {n : ℕ} (a b : Fin n × Bool) (hne : a≠b) :
    (Finsupp.single a 1 : Exponent n)≠Finsupp.single b 1 := by
  intro h
  have he := congrArg (fun d : Exponent n => d a) h
  simp [Finsupp.single_eq_of_ne hne,Finsupp.single_eq_of_ne (Ne.symm hne)] at he

/-- An ordered difference has attained minimum prefix degree 1 if
its later variable is inside the prefix, 0 otherwise. The
later-variable coefficient is exactly one and nonzero. -/
theorem difference_minimum {n : ℕ} (j : ℕ) (a b : Fin n × Bool)
    (hab : a≠b) (hle : a.1.val≤b.1.val) :
    exactMinimum j (if b.1.val<j then 1 else 0) (difference a b) := by
  classical
  refine ⟨?_,⟨Finsupp.single b 1,?_,prefixDegree_single j b⟩⟩
  · intro d hd
    rw [difference_coeff] at hd
    by_cases hb : d=Finsupp.single b 1
    · rw [hb,prefixDegree_single]
    · by_cases ha : d=Finsupp.single a 1
      · rw [ha,prefixDegree_single]
        split_ifs <;> omega
      · simp [ha,hb] at hd
  · rw [difference_coeff]
    simp [single_ne_of_ne b a (Ne.symm hab)]

/-- Actual ordered Vandermonde reaches exactly the prefix minimum
sum of the labels 0,…,2j−1. -/
theorem orderedVandermonde_minimum (n j : ℕ) (hj : j≤n) :
    exactMinimum j (∑ i ∈ Finset.range (2*j),i) (orderedVandermonde n) := by
  classical
  unfold orderedVandermonde
  rw [← ordered_pair_count n j hj]
  apply exactMinimum_product
  intro l _
  apply exactMinimum_product
  intro i _
  let a := particleAt (Fin.castLE (Nat.le_of_lt l.isLt) i)
  let b := particleAt l
  have hin : (Fin.castLE (Nat.le_of_lt l.isLt) i : Fin (2*n))≠l := by
    intro he
    have hh := congrArg Fin.val he
    have hi := i.isLt
    change i.val=l.val at hh
    omega
  have hab : a≠b := (particleEquiv n).symm.injective.ne hin
  have hle : a.1.val≤b.1.val := by
    change i.val/2≤l.val/2
    have hi := i.isLt
    omega
  have he : (b.1.val<j) ↔ l.val<2*j := particleAt_prefix l j
  have hh : (if l.val<2*j then 1 else 0)=(if b.1.val<j then 1 else 0) := by simp only [he]
  rw [hh]
  exact difference_minimum j a b hab hle

theorem exactMinimum_pow {n : ℕ} (j c k : ℕ) (P : Poly n)
    (h : exactMinimum j c P) : exactMinimum j (k*c) (P^k) := by
  induction k with
  | zero => simpa using exactMinimum_one (n:=n) j
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact exactMinimum_mul j _ _ _ _ ih h

theorem vandermondePower_minimum (n k j : ℕ) (hj : j≤n) :
    exactMinimum j (k*(∑ i ∈ Finset.range (2*j),i)) ((orderedVandermonde n)^k) :=
  exactMinimum_pow j _ k _ (orderedVandermonde_minimum n j hj)

end FQHEResearch.JainVandermondeMinimum
