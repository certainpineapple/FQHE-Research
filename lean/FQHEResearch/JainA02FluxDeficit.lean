import FQHEResearch.JainA02FluxOperators
import FQHEResearch.JainA02LadderAlgebra

open scoped BigOperators
namespace FQHEResearch.JainA02FluxDeficit
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02LadderAlgebra

theorem deficit_bound {N M : ℕ} (S : Finset (Fin (N+1))) (a : Config N M) :
    configDeficit S a≤S.card*M := by
  unfold configDeficit
  calc
    _ ≤ ∑ i∈S,M := Finset.sum_le_sum (fun i _=>Nat.le_of_lt_succ (a i).isLt)
    _ = _ := by simp

theorem deficit_step {N M : ℕ} (S : Finset (Fin (N+1))) (i : Fin (N+1)) (hi : i∈S)
    (a b : Config N M) (ho : sameOutside i a b) (h : (a i).val=(b i).val+1) :
    configDeficit S a=configDeficit S b+1 := by
  unfold configDeficit
  rw [← Finset.sum_erase_add S _ hi,← Finset.sum_erase_add S _ hi]
  have he : (∑ j∈S.erase i,(a j).val)=∑ j∈S.erase i,(b j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ho j (Finset.mem_erase.mp hj).1]
  rw [he,h]
  omega

theorem raiseMatrix_zero_of_deficit {N M : ℕ} (S : Finset (Fin (N+1))) (a b : Config N M)
    (h : configDeficit S a≠configDeficit S b+1) : raiseMatrix S b a=0 := by
  classical
  unfold raiseMatrix
  apply Finset.sum_eq_zero
  intro i hi
  unfold localRaise
  split
  next ho=>
    unfold raiseEntry
    split
    next he=>exact False.elim (h (deficit_step S i hi a b ho he))
    next=>rfl
  next=>rfl

theorem lowerMatrix_zero_of_deficit {N M : ℕ} (S : Finset (Fin (N+1))) (a b : Config N M)
    (h : configDeficit S b≠configDeficit S a+1) : lowerMatrix S b a=0 := by
  classical
  unfold lowerMatrix
  apply Finset.sum_eq_zero
  intro i hi
  unfold localLower
  split
  next ho=>
    unfold lowerEntry
    split
    next he=>exact False.elim (h (deficit_step S i hi b a (fun j hj=>(ho j hj).symm) he))
    next=>rfl
  next=>rfl

/-- Actual repeated raising lowers the finite cluster deficit
by exactly one each time. No assumed nilpotent generator. -/
theorem raise_iter_zero_above {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M)
    (r : ℕ) (b : Config N M) (h : S.card*M<configDeficit S b+r) :
    coeffVector (descent (raiseFlux S) r f) b=0 := by
  induction r generalizing b with
  | zero=>exact False.elim (by have he:=deficit_bound S b; omega)
  | succ r ih=>
    rw [descent,raiseFlux_coeff]
    apply Finset.sum_eq_zero
    intro a _
    by_cases he : configDeficit S a=configDeficit S b+1
    · rw [ih a (by omega),mul_zero]
    · rw [raiseMatrix_zero_of_deficit S a b he,zero_mul]

theorem actual_raising_nilpotent {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M) :
    descent (raiseFlux S) (S.card*M+1) f=0 := by
  apply coeffVector_injective
  funext b
  rw [map_zero]
  exact raise_iter_zero_above S f _ b (by omega)

/-- Actual lowering also increments the bounded cluster
deficit. It cannot produce an infinite descendant chain. -/
theorem lower_iter_zero_below {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M)
    (r : ℕ) (b : Config N M) (h : configDeficit S b<r) :
    coeffVector (descent (lowerFlux S) r f) b=0 := by
  induction r generalizing b with
  | zero=>omega
  | succ r ih=>
    rw [descent,lowerFlux_coeff]
    apply Finset.sum_eq_zero
    intro a _
    by_cases he : configDeficit S b=configDeficit S a+1
    · rw [ih a (by omega),mul_zero]
    · rw [lowerMatrix_zero_of_deficit S a b he,zero_mul]

theorem actual_lowering_nilpotent {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M) :
    descent (lowerFlux S) (S.card*M+1) f=0 := by
  apply coeffVector_injective
  funext b
  rw [map_zero]
  exact lower_iter_zero_below S f _ b (by have h:=deficit_bound S b; omega)

end FQHEResearch.JainA02FluxDeficit
