import FQHEResearch.JainA08GraphDegrees

/-! Induced edge weights. Using the complement keeps both the deficit of the
distinguished row and the excess at its weight-two edges in the count. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

variable {h r : ℕ}

noncomputable def internal (S : Finset (Vertex h r)) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, wt u v

private theorem sum_sides (S : Finset (Vertex h r)) (f : Vertex h r → ℕ) :
    (∑ v ∈ S, f v) = (∑ a ∈ S.toLeft, f (.inl a)) + ∑ b ∈ S.toRight, f (.inr b) := by
  have e := Finset.map_inl_disjUnion_map_inr S.toLeft S.toRight
  rw [Finset.toLeft_disjSum_toRight] at e
  conv_lhs => rw [← e, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

private theorem same_edges (X : Finset (Row h r)) :
    (∑ a ∈ X, ∑ b ∈ X, if index a < index b then 2 else 0) + X.card = X.card * X.card := by
  let g := fun a b : Row h r => if index a < index b then 2 else 0
  have e (a : Row h r) (ha : a ∈ X) :
      (∑ b ∈ X, g a b) + (∑ b ∈ X, g b a) + 2 = X.card * 2 := by
    have e' (b : Row h r) :
        g a b + g b a + (if a = b then 2 else 0) = 2 := by
      unfold g
      rw [same_wt]
      split <;> decide
    have H := Finset.sum_congr (s₁ := X) rfl fun b _ => e' b
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos ha, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_id] using H
  have H := Finset.sum_congr (s₁ := X) rfl e
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at H
  rw [Finset.sum_comm (f := fun a b => g b a), ← Nat.mul_assoc] at H
  unfold g at H
  omega

private theorem row_bound (X Y : Finset (Row h r)) (ha : (.inl big : Row h r) ∉ X) :
    X.card * Y.card ≤ (∑ a ∈ X, ∑ b ∈ Y, cross a b) + X.card := by
  have e (a : Row h r) (h₁ : a ∈ X) : Y.card ≤ (∑ b ∈ Y, cross a b) + 1 := by
    have hc := Finset.sum_add_sum_compl Y (cross a)
    rw [cross_row] at hc
    have hle : (∑ b ∈ Yᶜ, cross a b) ≤ (Yᶜ).card := by
      simpa using Finset.sum_le_sum (s := Yᶜ) (fun b _ =>
        cross_le a b (fun eq => ha (eq ▸ h₁)))
    have hcard := Finset.card_add_card_compl Y
    rw [card_row] at hcard
    omega
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum e

private theorem col_bound (X Y : Finset (Row h r)) (ha : (.inl big : Row h r) ∈ X) :
    X.card * Y.card ≤ (∑ a ∈ X, ∑ b ∈ Y, cross a b) + Y.card := by
  have e (b : Row h r) (_ : b ∈ Y) : X.card ≤ (∑ a ∈ X, cross a b) + 1 := by
    have hc := Finset.sum_add_sum_compl X (fun a => cross a b)
    rw [cross_col] at hc
    have hle : (∑ a ∈ Xᶜ, cross a b) ≤ (Xᶜ).card := by
      simpa using Finset.sum_le_sum (s := Xᶜ) (fun a ha' =>
        cross_le a b (fun eq => Finset.mem_compl.mp ha' (eq.symm ▸ ha)))
    have hcard := Finset.card_add_card_compl X
    rw [card_row] at hcard
    omega
  rw [Finset.sum_comm, Nat.mul_comm]
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum e

/-- The paper's bound before splitting by parity of the cluster size. -/
theorem internal_bound (S : Finset (Vertex h r)) :
    let x := S.toLeft.card
    let y := S.toRight.card
    x*x + y*y + x*y ≤ internal S + (x+y) + max x y := by
  let X := S.toLeft
  let Y := S.toRight
  have hc : X.card * Y.card ≤ (∑ a ∈ X, ∑ b ∈ Y, cross a b) + max X.card Y.card := by
    by_cases ha : (.inl big : Row h r) ∈ X
    · exact (col_bound X Y ha).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (row_bound X Y ha).trans (Nat.add_le_add_left (le_max_left _ _) _)
  have hx := same_edges X
  have hy := same_edges Y
  unfold internal
  rw [sum_sides S]
  simp only [sum_sides S, wt, Finset.sum_const_zero, Nat.zero_add, Finset.sum_add_distrib]
  dsimp [X, Y] at *
  omega

end FQHEResearch.JainA08Graph
