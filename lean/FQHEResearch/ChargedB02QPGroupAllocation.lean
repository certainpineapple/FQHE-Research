import FQHEResearch.ChargedB02QPWeightedGroupFactor
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace FQHEResearch
open scoped BigOperators

/-- Slot labels for h three-electron groups and p two-electron groups.
These are the actual finite slots permuted by a Slater determinant. -/
abbrev ChargedQPGroupSlots (h p : ℕ) := (Fin h × Fin 3) ⊕ (Fin p × Fin 2)

def chargedQPHighCount {I : Type*} [Fintype I] (high : I→Bool) : ℕ :=
  ∑ i : I, if high i then 1 else 0

def chargedQPTripleHighCount {I : Type*} (h p : ℕ)
    (high : I→Bool) (r : ChargedQPGroupSlots h p→I) (i : Fin h) : ℕ :=
  ∑ j : Fin 3, if high (r (Sum.inl (i,j))) then 1 else 0

def chargedQPPairHighCount {I : Type*} (h p : ℕ)
    (high : I→Bool) (r : ChargedQPGroupSlots h p→I) (i : Fin p) : ℕ :=
  ∑ j : Fin 2, if high (r (Sum.inr (i,j))) then 1 else 0

/-- The global high-row count is preserved by every exact Slater row
permutation, and splits into the actual group occupancies. -/
theorem chargedQPGroupHighCount_partition {I : Type*} [Fintype I]
    (h p : ℕ) (high : I→Bool) (r : ChargedQPGroupSlots h p≃I) :
    (∑ i : Fin h, chargedQPTripleHighCount h p high r i)+
      (∑ i : Fin p,chargedQPPairHighCount h p high r i)=chargedQPHighCount high := by
  classical
  unfold chargedQPTripleHighCount chargedQPPairHighCount chargedQPHighCount
  let f : ChargedQPGroupSlots h p→ℕ := fun i=>if high (r i) then 1 else 0
  have he : (∑ i : ChargedQPGroupSlots h p,f i)=∑ j : I,if high j then 1 else 0 :=
    Fintype.sum_equiv r f (fun j=>if high j then 1 else 0) (fun i=>rfl)
  rw [Fintype.sum_sum_type] at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  exact he

/-- For h=2d high rows, there must be exactly one high row in
each of the h trimers and zero in the p pairs, once allocations
with a zero-high trimer have been removed using its actual local
alternating physical identity. This is not an extra assumption
on individual Slater row permutations. -/
theorem chargedQPGroupHighCount_exact {I : Type*} [Fintype I]
    (h p : ℕ) (high : I→Bool) (r : ChargedQPGroupSlots h p≃I)
    (htotal : chargedQPHighCount high=h)
    (hne : ∀ i,1≤chargedQPTripleHighCount h p high r i) :
    (∀ i,chargedQPTripleHighCount h p high r i=1) ∧
    (∀ i,chargedQPPairHighCount h p high r i=0) := by
  classical
  let a := chargedQPTripleHighCount h p high r
  let b := chargedQPPairHighCount h p high r
  have hsum : (∑ i,a i)+(∑ j,b j)=h :=
    (chargedQPGroupHighCount_partition h p high r).trans htotal
  have hsplit : (∑ i,a i)=(∑ i,(a i-1))+h := by
    calc
      _ = ∑ i,((a i-1)+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Nat.sub_add_cancel (hne i)).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hsplit] at hsum
  have hz : (∑ i,(a i-1))=0 := by omega
  have hzb : (∑ j,b j)=0 := by omega
  constructor
  · intro i
    have hi : a i-1≤∑ j,(a j-1) := Finset.single_le_sum (f:=fun j : Fin h=>a j-1) (fun j hj=>Nat.zero_le _) (Finset.mem_univ i)
    have hj : 1≤a i := hne i
    change a i=1
    omega
  · intro j
    have hj : b j≤∑ i,b i := Finset.single_le_sum (fun i hi=>Nat.zero_le _) (Finset.mem_univ j)
    change b j=0
    omega

end FQHEResearch
