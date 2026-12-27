import FQHEResearch.JainA08GraphPerturb

/-! A sign-normalized coefficient is nonnegative for every labelling, and
strictly positive at the original labelling. This deals with cancellation
in the full symmetrization. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph
variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

private theorem Tight.equal_even (ht : Tight π) (u v : Vertex h r) (he : lab π u = lab π v) :
    wt u v = 0 ∨ wt u v = 2 := by
  have hs := ht.lab_slot he
  rcases u with a | a <;> rcases v with b | b
  · simp only [wt]; split <;> simp
  · exact .inl ((cross_zero a b).mpr hs)
  · exact .inl rfl
  · simp only [wt]; split <;> simp

private theorem Tight.edge_sign (ht : Tight π) (u v : Vertex h r) :
    lead π u v ^ wt u v = (-1 : ℤ) ^ neg π u v * |lead π u v| ^ wt u v := by
  rcases lt_trichotomy (lab π u) (lab π v) with hlt | he | hgt
  · have hn : lead π u v ≤ 0 := by rw [lead, if_neg hlt.ne]; omega
    rw [neg, if_pos hlt, ← mul_pow, abs_of_nonpos hn, neg_one_mul, neg_neg]
  · rw [neg, if_neg (not_lt_of_ge he.ge)]
    rcases ht.equal_even u v he with h | h <;> simp [h, sq_abs]
  · have hn : 0 ≤ lead π u v := by rw [lead, if_neg hgt.ne']; omega
    rw [neg, if_neg (not_lt_of_ge hgt.le), abs_of_nonneg hn, pow_zero, one_mul]

noncomputable def test (π : Equiv.Perm (Vertex h r)) :=
  (-1 : ℤ) ^ signExponent r * (reading π).coeff (budget h)

theorem Tight.test_eq (ht : Tight π) : test π = ∏ u, ∏ v, |lead π u v| ^ wt u v := by
  unfold test
  rw [leading_coeff ht]
  simp only [ht.edge_sign, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  obtain ⟨m, hm⟩ := ht.neg_sign
  rw [hm, pow_add, pow_mul, ← mul_assoc, ← mul_assoc, ← pow_add]
  simp [← two_mul, pow_mul]

theorem test_nonneg (π : Equiv.Perm (Vertex h r)) : 0 ≤ test π := by
  by_cases ht : Tight π
  · rw [ht.test_eq]
    exact Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
  simp [test, nonminimal_zero ht]

theorem test_positive : 0 < test (Equiv.refl (Vertex h r)) := by
  rw [identity_tight.test_eq]
  apply Finset.prod_pos
  intro u _
  apply Finset.prod_pos
  intro v _
  by_cases he : wt u v = 0
  · simp [he]
  apply pow_pos
  apply abs_pos.mpr
  change (if center u = center v then (offset u : ℤ) - offset v
    else (center u : ℤ) - center v) ≠ 0
  split
  · rename_i hc
    have hn : offset u ≠ offset v := fun h => he (identical_zero u v hc h)
    omega
  · omega

end FQHEResearch.JainA08Graph
