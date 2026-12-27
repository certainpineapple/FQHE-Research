import FQHEResearch.JainA08GraphStars

/-! Count negative cross-row factors. Each regular pair contributes one
sign against the large star, irrespective of the assignment of centers. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

def negCross (π : Equiv.Perm (Vertex h r)) (a b : Row h r) :=
  if lab π (.inl a) < lab π (.inr b) then cross a b else 0

def inversions {r : ℕ} (f : Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, if f i < f j then 1 else 0

theorem twice_inv {f : Fin r → ℕ} (hf : Function.Injective f) :
    2 * inversions f + r = r*r := by
  let g (i j : Fin r) := if f i < f j then 1 else 0
  have e (i j : Fin r) : g i j + g j i + (if i = j then 1 else 0) = 1 := by
    by_cases he : i = j
    · subst j; simp [g]
    have hn := hf.ne he
    unfold g; split_ifs <;> omega
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => e i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one] at H
  rw [Finset.sum_comm (f := fun i j => g j i)] at H
  unfold g at H
  unfold inversions
  omega

theorem Tight.ordinary_big (ht : Tight π) (j : Fin r) :
    negCross π (.inl big) (.inl (regular j)) +
      negCross π (.inl (regular j)) (.inl big) = 1 := by
  change (if lab π (coreA big) < lab π (coreB (regular j)) then 1 else 0) +
    (if lab π (coreA (regular j)) < lab π (coreB big) then 1 else 0) = 1
  rw [← (ht.regular_labels j).1]
  rcases Nat.eq_zero_or_pos h with he | hp
  · rw [← ht.big_zero he]
    have hn : lab π (coreA big) ≠ lab π (coreA (regular j)) := by
      intro e
      have : (big : Slot h r) = regular j := ht.lab_slot e
      contradiction
    split_ifs <;> omega
  · have ha := ht.outside hp (coreA big) (by intro k; simp [slot, coreA, left, big, regular])
    have hb := ht.outside hp (coreB big) (by intro k; simp [slot, coreB, right, big, regular])
    have hc := (ht.regular_labels j).2 hp
    split_ifs <;> omega

theorem Tight.ordinary_smalls (ht : Tight π) (j : Fin r) (i : Fin h) :
    negCross π (.inl (regular j)) (.inl (small i)) +
      negCross π (.inl (regular j)) (.inr i) = 2 := by
  have hp := Nat.zero_lt_of_lt i.isLt
  have ha := ht.outside hp (coreB (small i)) (by intro k; simp [slot, coreB, right, small, regular])
  have hb := ht.outside hp (extraB i) (by intro k; simp [slot, extraB, right, big, regular])
  have hc := (ht.regular_labels j).2 hp
  change (if lab π (coreA (regular j)) < lab π (coreB (small i)) then 1 else 0) +
    (if lab π (coreA (regular j)) < lab π (extraB i) then 1 else 0) = 2
  split_ifs <;> omega

theorem Tight.ordinary_pair (ht : Tight π) (j k : Fin r) :
    negCross π (.inl (regular j)) (.inl (regular k)) =
      if lab π (coreA (regular j)) < lab π (coreA (regular k)) then 1 else 0 := by
  rw [(ht.regular_labels k).1]
  by_cases he : j = k
  · subst k
    rw [← (ht.regular_labels j).1, if_neg (lt_irrefl _)]
    simp [negCross, cross, left, right, regular]
  · simp [negCross, coreA, coreB, cross, left, right, regular, big, he]

theorem Tight.duplicate (ht : Tight π) (i : Fin h) (b : Row h r) :
    negCross π (.inl (small i)) b = negCross π (.inr i) b := by
  unfold negCross
  rw [show lab π (.inl (.inl (small i))) = lab π (.inl (.inr i)) from (ht.small_labels i).1]
  rfl

end FQHEResearch.JainA08Graph
