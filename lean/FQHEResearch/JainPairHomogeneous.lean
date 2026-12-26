import FQHEResearch.JainPrefixLeadingProduct
import FQHEResearch.JainVandermondeMinimum
import FQHEResearch.JainMixedPairOffsets

open scoped BigOperators
namespace FQHEResearch.JainPairHomogeneous
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPrefixLeadingProduct
open FQHEResearch.JainVandermondeMinimum
open FQHEResearch.JainPairPowerRemultiply
open FQHEResearch.JainMixedPairOffsets

theorem homogeneousPrefix_one {n : ℕ} :
    homogeneousPrefix (fun _ : Fin (n+1) => 0) (1 : Poly n) := by
  intro d hd j
  by_cases h : d=0
  · simp [h,prefixDegree]
  · have hz : MvPolynomial.coeff d (1 : Poly n)=0 := by simp [h,Ne.symm h,MvPolynomial.coeff_one]
    exact (hd hz).elim

/-- Both actual variables in one pair have identical prefix
degree, so the full local difference is homogeneous in that
prefix grading. -/
theorem pairHomogeneous {n : ℕ} (i : Fin n) :
    homogeneousPrefix (fun j => if i.val<j.val then 1 else 0)
      (pairDifference (i,false) (i,true)) := by
  intro d hd j
  change MvPolynomial.coeff d (difference (i,false) (i,true))≠0 at hd
  rw [difference_coeff] at hd
  by_cases ht : d=Finsupp.single (i,true) 1
  · rw [ht,prefixDegree_single]
  · by_cases hf : d=Finsupp.single (i,false) 1
    · rw [hf,prefixDegree_single]
    · simp [ht,hf] at hd

theorem homogeneousPrefix_pow {n : ℕ} (B : Fin (n+1) → ℕ) (P : Poly n)
    (h : homogeneousPrefix B P) (k : ℕ) :
    homogeneousPrefix (fun j=>k*B j) (P^k) := by
  induction k with
  | zero => simpa using homogeneousPrefix_one (n:=n)
  | succ k ih =>
    rw [pow_succ]
    have he : (fun j => (k+1)*B j)=(fun j => k*B j+B j) := by funext j; rw [Nat.succ_mul]
    rw [he]
    exact homogeneousPrefix_mul _ _ _ _ ih h

theorem homogeneousPrefix_prod {n : ℕ} {I : Type*} [DecidableEq I]
    (S : Finset I) (B : I → Fin (n+1) → ℕ) (P : I → Poly n)
    (h : ∀ i∈S,homogeneousPrefix (B i) (P i)) :
    homogeneousPrefix (fun j => ∑ i∈S,B i j) (∏ i∈S,P i) := by
  induction S using Finset.induction_on with
  | empty => simpa using homogeneousPrefix_one (n:=n)
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have he : (fun j => ∑ i∈insert a S,B i j)=(fun j=>B a j+∑ i∈S,B i j) := by
      funext j
      rw [Finset.sum_insert ha]
    rw [he]
    exact homogeneousPrefix_mul _ _ _ _
      (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Within-pair Δ powers are completely homogeneous under
simultaneous even-prefix grading, exactly k times pair count. -/
theorem wordPairProduct_homogeneous (n k : ℕ) :
    homogeneousPrefix (fun j : Fin (n+1) => k*j.val)
      (wordPairProduct (fun _ : Fin n => k)) := by
  unfold wordPairProduct
  have h := homogeneousPrefix_prod (Finset.univ : Finset (Fin n))
    (fun i j => k*(if i.val<j.val then 1 else 0))
    (fun i => pairDifference (i,false) (i,true)^k)
    (fun i _ => homogeneousPrefix_pow _ _ (pairHomogeneous i) k)
  have he : (fun j : Fin (n+1) => ∑ i : Fin n,k*(if i.val<j.val then 1 else 0))=
      (fun j => k*j.val) := by
    funext j
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i : ℕ => if i<j.val then (1:ℕ) else 0),← Finset.sum_filter]
    have hf : (Finset.range n).filter (fun i => i<j.val)=Finset.range j.val := by
      ext i
      have hj := j.isLt
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [hf]
    simp
  rw [he] at h
  exact h

end FQHEResearch.JainPairHomogeneous
