import FQHEResearch.JainA02OriginalEq13

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02AlgebraicZeroUpper

variable {m : ℕ}

/-- Squared Vandermonde on one unlabelled group. -/
noncomputable def squareDelta (I : Finset (Fin (m+1))) : P m :=
  ∏ i ∈ I, ∏ j ∈ I, if i < j then (X j - X i)^2 else 1

theorem squareDelta_insert (I : Finset (Fin (m+1))) (a : Fin (m+1)) (ha : a ∉ I) :
    squareDelta (insert a I) = (∏ i ∈ I, (X i - X a)^2) * squareDelta I := by
  unfold squareDelta
  rw [Finset.prod_insert ha]
  simp only [Finset.prod_insert ha, lt_self_iff_false, if_false, one_mul]
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hn : a ≠ i := fun he => ha (he.symm ▸ hi)
  rcases lt_or_gt_of_ne hn with h | h
  · simp [h, not_lt_of_ge h.le]
  · simp [h, not_lt_of_ge h.le]
    ring

theorem squareDelta_rename (I : Finset (Fin (m+1))) (σ : Equiv.Perm (Fin (m+1))) :
    rename σ (squareDelta I) = squareDelta (I.map σ.toEmbedding) := by
  induction I using Finset.induction_on with
  | empty => simp [squareDelta]
  | @insert a I ha ih =>
    rw [squareDelta_insert I a ha, map_mul, ih, Finset.map_insert,
      squareDelta_insert _ _ (by simpa using ha)]
    simp only [Finset.prod_map, map_prod, map_pow, map_sub, rename_X, Equiv.toEmbedding_apply]

theorem squareDelta_dvd (I : Finset (Fin (m+1))) {a b : Fin (m+1)}
    (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
    (X b-X a)^2 ∣ squareDelta I := by
  rw [← Finset.insert_erase ha, squareDelta_insert _ _ (by simp)]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm,hb⟩)) _

theorem squareDelta_outside (I : Finset (Fin (m+1))) (a : Fin (m+1)) (ha : a ∉ I) :
    degreeOf a (squareDelta I) ≤ 0 := by
  unfold squareDelta
  apply (degreeOf_prod_le _ _ _).trans
  apply Finset.sum_le_card_nsmul _ _ 0 _ |>.trans (by simp)
  intro i hi
  apply (degreeOf_prod_le _ _ _).trans
  apply Finset.sum_le_card_nsmul _ _ 0 _ |>.trans (by simp)
  intro j hj
  have hi' : a ≠ i := fun he => ha (he.symm ▸ hi)
  have hj' : a ≠ j := fun he => ha (he.symm ▸ hj)
  split
  · apply (degreeOf_pow_le _ _ _).trans
    apply (Nat.mul_le_mul_left _ (degreeOf_sub_le _ _ _)).trans
    simp [degreeOf_X, hi', hj', hi'.symm, hj'.symm]
  · rw [← map_one (C : ℂ →+* P m), degreeOf_C]

theorem squareDelta_degree (I : Finset (Fin (m+1))) (a : Fin (m+1)) (ha : a ∈ I) :
    degreeOf a (squareDelta I) ≤ 2*(I.card-1) := by
  have hz := squareDelta_outside (I.erase a) a (by simp)
  conv_lhs => rw [← Finset.insert_erase ha, squareDelta_insert _ _ (by simp)]
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (degreeOf_prod_le _ _ _) hz).trans
  rw [add_zero, ← Finset.card_erase_of_mem ha, Nat.mul_comm, ← Nat.nsmul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  apply (degreeOf_pow_le _ _ _).trans
  apply (Nat.mul_le_mul_left _ (degreeOf_sub_le _ _ _)).trans
  simp [degreeOf_X]
  split <;> decide

end FQHEResearch.PairedH01
