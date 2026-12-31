import FQHEResearch.JainA02GroupingShiftBridge
import FQHEResearch.JainA02MaximalPairs

/-! A graph for lifting coefficients of a fixed pair layer.
Two equal rows of length k have a missing matching. The third row
contains b singletons. Each row contributes a squared Vandermonde. -/

namespace FQHEResearch.TwoHoles.Grid

abbrev V (k b : ℕ) := Fin k ⊕ Fin k ⊕ Fin b
abbrev W (k b : ℕ) := Fin k ⊕ Fin b

variable {k b : ℕ}

def left (i : Fin k) : V k b := .inl i
def right (i : Fin k) : V k b := .inr (.inl i)
def lone (a : Fin b) : V k b := .inr (.inr a)

def merge : V k b → W k b := Sum.elim Sum.inl id

def edges : V k b → V k b → ℕ
  | .inl i, .inl j => if i = j then 0 else 1
  | .inl i, .inr (.inl j) => if i = j then 0 else 1
  | .inl _, .inr (.inr _) => 1
  | .inr (.inl i), .inr (.inl j) => if i = j then 0 else 1
  | .inr (.inl _), .inr (.inr _) => 1
  | .inr (.inr i), .inr (.inr j) => if i = j then 0 else 1
  | _, _ => 0

theorem edges_zero (u v : V k b) :
    edges u v = 0 ∧ edges v u = 0 ↔ merge u = merge v := by
  rcases u with i|i|t <;> rcases v with j|j|r <;> simp [edges,merge,eq_comm] <;> split <;> simp_all

theorem card_v (k b : ℕ) : Fintype.card (V k b) = 2*k+b := by
  simp [V]; omega

theorem row_sum {a : ℕ} (i : Fin a) :
    ∑ j : Fin a, (if i = j then 0 else 1 : ℕ) = a-1 := by
  have he : ∑ j : Fin a, (if i = j then 0 else 1 : ℕ) =
      ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),if_pos rfl,zero_add]
    exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1.symm
  rw [he]
  simp [Finset.card_erase_of_mem]

def incident (v : V k b) := (∑ u, edges v u) + ∑ u, edges u v

theorem left_degree (i : Fin k) :
    incident (left i : V k b) = 3*(k-1)+b := by
  simp only [incident,Fintype.sum_sum_type,edges,left,row_sum]
  simp [eq_comm,row_sum]
  omega

theorem right_degree (i : Fin k) :
    incident (right i : V k b) = 3*(k-1)+b := by
  simp only [incident,Fintype.sum_sum_type,edges,right,row_sum]
  simp [eq_comm,row_sum]
  omega

theorem lone_degree (i : Fin b) :
    incident (lone i : V k b) = 2*k+2*(b-1) := by
  simp only [incident,Fintype.sum_sum_type,edges,lone,row_sum]
  simp [eq_comm,row_sum]
  omega

end FQHEResearch.TwoHoles.Grid
