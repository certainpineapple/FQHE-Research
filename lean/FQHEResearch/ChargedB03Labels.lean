import FQHEResearch.ChargedB03Ordinary

/-! Occupied two-level lists in B.16. The missing orbital in
each case is the last one of the indicated level. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert JainA05LocalRows
open Exciton hiding Peak

variable {n p : ℕ}

def sphere (n p : ℕ) := p*(2*n)+(n-1)

theorem sphere_eq (hn : 1 ≤ n) (p : ℕ) : sphere n p = (2*p+1)*n-1 := by
  unfold sphere
  rw [add_mul,one_mul,show 2*p*n=p*(2*n) by ring]
  omega

noncomputable def upperList (n : ℕ) : Fin (2*n+1) ≃ Fin n ⊕ Fin (n+1) :=
  Fintype.equivOfCardEq (by simp; omega)

noncomputable def lowerList (hn : 4 ≤ n) : Fin (2*n+1) ≃ Fin (n-1) ⊕ Fin (n+2) :=
  Fintype.equivOfCardEq (by simp; omega)

noncomputable def innerList (hn : 4 ≤ n) : Fin (2*n) ≃ Fin (n-1) ⊕ Fin (n-1+2) :=
  Fintype.equivOfCardEq (by simp; omega)

noncomputable def upperHole (n p : ℕ) :=
  localDet p (block (upperList n) (slope (p*(2*n)) (n-1)))

noncomputable def lowerHole (hn : 4 ≤ n) (p : ℕ) :=
  localDet p (block (lowerList hn) (slope (p*(2*n)) (n-1)))

theorem upper_hole (hn : 4 ≤ n) (hp : 1 ≤ p) :
    ∃ x : H (2*n) (sphere n p), Peak (n+1) x ∧ x ∈ sector p (n-1) (2*n) ∧
      polynomial _ _ x = upperHole n p := by
  apply ordinary_peak hp (by omega) (upperList n) (by omega) (by omega)
  rw [show n-1+2=n+1 by omega,Nat.add_sub_cancel]
  ring

theorem lower_hole (hn : 4 ≤ n) (hp : 1 ≤ p) :
    ∃ y : H (2*n) (sphere n p), Peak (n-1) y ∧ y ∈ sector p (n-1) (2*n) ∧
      polynomial _ _ y = lowerHole hn p := by
  apply ordinary_peak hp (by omega) (lowerList hn) (by omega) (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one,show k+1+2-1=k+2 by omega]
  ring

end FQHEResearch.SingleHole
