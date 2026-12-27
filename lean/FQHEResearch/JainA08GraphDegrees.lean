import FQHEResearch.JainA08GraphDefs

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

variable {h r : ℕ}

private theorem missing {n : ℕ} (i : Fin n) :
    (∑ j, if i = j then 0 else 1) + 1 = n := by
  have e (j : Fin n) : (if i = j then 0 else 1) + (if i = j then 1 else 0) = 1 := by
    split <;> decide
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => e j
  simpa [Finset.sum_add_distrib] using s

theorem cross_row (a : Row h r) : ∑ b, cross a b = 2*h+r := by
  rcases a with (u | i | j) | i
  · simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall]; omega
  · have hs := missing i
    simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall]
    omega
  · have hs := missing j
    simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall]
    omega
  · have hs := missing i
    simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall]
    omega

theorem cross_col (b : Row h r) : ∑ a, cross a b = 2*h+r := by
  rcases b with (u | i | j) | i
  · simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall]; omega
  · have hs := missing i
    simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall, eq_comm]
    omega
  · have hs := missing j
    simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall, eq_comm]
    omega
  · simp [Fintype.sum_sum_type, cross, left, right, big, small, isSmall]; omega

theorem row_degree (a : Row h r) : (∑ b, if a = b then 0 else 2) = 2*(2*h+r) := by
  have e (b : Row h r) :
      (if a = b then 0 else 2) + (if a = b then 2 else 0) = 2 := by
    split <;> decide
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => e b
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, card_row, nsmul_eq_mul, Nat.cast_id] at s
  omega

theorem degree (v : Vertex h r) : (∑ w, (wt v w + wt w v)) = 3*(2*h+r) := by
  rw [Fintype.sum_sum_type]
  rcases v with a | b
  · simp only [wt, same_wt, Nat.add_zero, row_degree, cross_row]
    omega
  · simp only [wt, same_wt, Nat.zero_add, row_degree, cross_col]
    omega

end FQHEResearch.JainA08Graph
