import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace FQHEResearch.JainA02PartitionBudget

/-- The exact degree budgets from physical Eq15, after taking
a lexicographically maximal nonzero center partition. The
external mixed factor degree is 2h(a_i−1), and the intergroup
factor degree is 2∑min(a_i,a_j). -/
theorem center_budget_cancel (h a b : ℕ) (ha : 0<a)
    (hb : 2*b+2*h*(a-1)≤2*h*a) : b≤h := by
  have he : a-1+1=a := by omega
  have hm := congrArg (fun t : ℕ=>2*h*t) he
  change 2*h*(a-1+1)=2*h*a at hm
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

/-- All group sizes are positive. The degree bound on the
smallest group, together with the residual singleton degree
bound, forces exactly h+1 groups and a smallest size one.
This is the literal original inequality chain, without
assuming the target partition shape. -/
theorem group_count (k h g : ℕ) (a : Fin g→ℕ)
    (hg : 0<g) (ha : ∀ i,0<a i) (hs : ∑ i,a i=k)
    (hz : k-g≤k-h-1) (hk : h+1≤k)
    (hw : ∀ i, 2*(∑ j∈Finset.univ.erase i,min (a i) (a j))+
        2*h*(a i-1)≤2*h*a i) :
    g=h+1 ∧ k≥h+1 := by
  classical
  have hkg : g≤k := by
    calc
      g = ∑ _i : Fin g,1 := by simp
      _ ≤ ∑ i,a i := Finset.sum_le_sum (fun i _=>ha i)
      _ = k := hs
  have hglo : h+1≤g := by omega
  let i : Fin g := ⟨0,hg⟩
  have hb := center_budget_cancel h (a i) _ (ha i) (hw i)
  have hmin (j : Fin g) : 1≤min (a i) (a j) := le_min (ha i) (ha j)
  have hh : g-1≤h := by
    calc
      g-1 = ∑ _j∈Finset.univ.erase i,1 := by simp
      _ ≤ ∑ j∈Finset.univ.erase i,min (a i) (a j) := Finset.sum_le_sum (fun j _=>hmin j)
      _ ≤ h := hb
  exact ⟨by omega,hk⟩

/-- Every distinct pair of groups has min size one. This rules
out two groups larger than one without relying on sorting or
a choice of the smallest group. -/
theorem pair_min_one (h g : ℕ) (a : Fin g→ℕ) (hg : g=h+1)
    (ha : ∀ i,0<a i)
    (hw : ∀ i, 2*(∑ j∈Finset.univ.erase i,min (a i) (a j))+
        2*h*(a i-1)≤2*h*a i)
    (i j : Fin g) (hij : i≠j) : min (a i) (a j)=1 := by
  classical
  have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  have hb := center_budget_cancel h (a i) _ (ha i) (hw i)
  have hs := Finset.sum_erase_add (s:=Finset.univ.erase i)
    (f:=fun r=>min (a i) (a r)) hj
  have hcard : (Finset.univ.erase i |>.erase j).card=h-1 := by
    rw [Finset.card_erase_of_mem hj]
    simp [hg]
  have hsum : h-1≤∑ r∈(Finset.univ.erase i).erase j,min (a i) (a r) := by
    calc
      h-1 = ∑ _r∈(Finset.univ.erase i).erase j,1 := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum (fun r _=>le_min (ha i) (ha r))
  have hh : 0<h := by
    have hd := Finset.card_pos.mpr ⟨j,hj⟩
    simp [hg] at hd
    omega
  have hm : 1≤min (a i) (a j) := le_min (ha i) (ha j)
  dsimp only at hs
  omega

/-- The exact shape (k−h,1,…,1). A distinguished non-unit
group exists if k>h+1; this includes the case where all entries are one. -/
theorem unique_partition (k h g : ℕ) (a : Fin g→ℕ)
    (hg : g=h+1) (ha : ∀ i,0<a i) (hs : ∑ i,a i=k)
    (hw : ∀ i, 2*(∑ j∈Finset.univ.erase i,min (a i) (a j))+
        2*h*(a i-1)≤2*h*a i) :
    ∃ i : Fin g,a i=k-h ∧ ∀ j,j≠i→a j=1 := by
  classical
  have hpair (i j : Fin g) (hne : i≠j) := pair_min_one h g a hg ha hw i j hne
  obtain ⟨i,hi⟩ : ∃ i : Fin g,∀ j,j≠i→a j=1 := by
    by_cases h : ∃ j,a j>1
    · obtain ⟨i,hi⟩ := h
      refine ⟨i,?_⟩
      intro j hj
      have hm := hpair i j hj.symm
      have hj' := ha j
      omega
    · refine ⟨⟨0,by omega⟩,?_⟩
      intro j _
      have hj := ha j
      have hn : ¬a j>1 := fun hn=>h ⟨j,hn⟩
      omega
  have he := Finset.sum_erase_add (s:=Finset.univ) (f:=a) (Finset.mem_univ i)
  have hh : (∑ j∈Finset.univ.erase i,a j)=h := by
    calc
      _ = ∑ _j∈Finset.univ.erase i,1 := Finset.sum_congr rfl
        (fun j hj=>hi j (Finset.mem_erase.mp hj).1)
      _ = h := by simp [hg]
  exact ⟨i,by omega,hi⟩

/-- In the original n=k+h notation, the unique partition
is (n−2h,1^h), n−2h≥1. Hence there are at most d possible
filtered layers, h≤floor((n−1)/2). -/
theorem allowed_layer (n k h g : ℕ) (hn : n=k+h) (hg : g=h+1)
    (a : Fin g→ℕ) (ha : ∀ i,0<a i) (hs : ∑ i,a i=k)
    (hw : ∀ i, 2*(∑ j∈Finset.univ.erase i,min (a i) (a j))+
        2*h*(a i-1)≤2*h*a i) :
    h≤(n-1)/2 ∧ ∃ i : Fin g,a i=n-2*h ∧ ∀ j,j≠i→a j=1 := by
  obtain ⟨i,hi,hall⟩ := unique_partition k h g a hg ha hs hw
  have hpos := ha i
  exact ⟨by omega,⟨i,by omega,hall⟩⟩

end FQHEResearch.JainA02PartitionBudget
