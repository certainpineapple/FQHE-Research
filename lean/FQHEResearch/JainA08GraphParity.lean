import FQHEResearch.JainA08GraphSign

/-! All minimal contributions to the pairing test have the same sign. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph
variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

def signExponent (r : ℕ) := r + inversions (fun i : Fin r => i.val)

private theorem split_row (f : Row h r → ℕ) :
    ∑ a, f a = f (.inl big) + (∑ i, (f (.inl (small i)) + f (.inr i))) +
      ∑ j, f (.inl (regular j)) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, big, small, regular]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change f (.inl (.inl ())) + _ + _ = _
  omega

private theorem large_row (π : Equiv.Perm (Vertex h r)) :
    ∃ m, (∑ b, negCross π (.inl big) b) =
      (∑ j, negCross π (.inl big) (.inl (regular j))) + 2*m := by
  rw [split_row]
  refine ⟨∑ i : Fin h, if lab π (coreA big) < lab π (coreB (small i)) then 1 else 0, ?_⟩
  have e (i : Fin h) : negCross π (.inl big) (.inl (small i)) +
      negCross π (.inl big) (.inr i) =
        2 * (if lab π (coreA big) < lab π (coreB (small i)) then 1 else 0) := by
    simp [negCross, cross, coreA, coreB, left, right, big, small, isSmall, mul_ite]
  have b : negCross π (.inl big) (.inl big) = 0 := by simp [negCross, cross, left, right]
  simp only [e, b, zero_add, ← Finset.mul_sum, add_comm]

private theorem Tight.regular_row (ht : Tight π) (j : Fin r) :
    negCross π (.inl big) (.inl (regular j)) + (∑ b, negCross π (.inl (regular j)) b) =
      1 + 2*h + ∑ k, if lab π (coreA (regular j)) < lab π (coreA (regular k)) then 1 else 0 := by
  rw [split_row, ← Nat.add_assoc, ← Nat.add_assoc, ht.ordinary_big]
  simp only [ht.ordinary_smalls, ht.ordinary_pair, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

theorem Tight.cross_sign (ht : Tight π) :
    ∃ m, (∑ a, ∑ b, negCross π a b) = signExponent r + 2*m := by
  let f (j : Fin r) := lab π (coreA (regular j))
  have hinv : inversions f = inversions (fun j : Fin r => j.val) := by
    have h₁ := twice_inv ht.reg_inj
    have h₂ := twice_inv (r := r) (f := fun j : Fin r => j.val) Fin.val_injective
    unfold f
    omega
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => ht.regular_row j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_add, mul_one] at H
  have hd (i : Fin h) :
      (∑ b, negCross π (.inl (small i)) b) = (∑ b, negCross π (.inr i) b) :=
    Finset.sum_congr rfl fun b _ => ht.duplicate i b
  obtain ⟨m, hm⟩ := large_row π
  refine ⟨m + (∑ i, ∑ b, negCross π (.inr i) b) + r*h, ?_⟩
  rw [split_row, hm]
  simp only [hd, Finset.sum_add_distrib]
  rw [signExponent, ← hinv]
  unfold inversions f
  rw [show r * (2*h) = 2*(r*h) by ring] at H
  omega

noncomputable def neg (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) :=
  if lab π u < lab π v then wt u v else 0

theorem Tight.neg_sign (ht : Tight π) :
    ∃ m, (∑ u, ∑ v, neg π u v) = signExponent r + 2*m := by
  let c : Vertex h r → Vertex h r → ℕ := fun u v =>
    Sum.elim (fun a => Sum.elim (fun _ => 0) (negCross π a) v) (fun _ => 0) u
  let extra (u v : Vertex h r) := (neg π u v - c u v) / 2
  have step (u v : Vertex h r) : neg π u v = c u v + 2 * extra u v := by
    rcases u with a | a <;> rcases v with b | b
    · simp only [c, extra, neg, wt, Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> decide
    · simp only [c, extra, neg, wt, Sum.elim_inl, Sum.elim_inr, negCross]
      simp
    · simp [c, extra, neg, wt]
    · simp only [c, extra, neg, wt, Sum.elim_inr]
      split_ifs <;> decide
  have cs : (∑ u, ∑ v, c u v) = ∑ a, ∑ b, negCross π a b := by
    rw [Fintype.sum_sum_type]
    simp only [c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const_zero, zero_add, add_zero]
  obtain ⟨m, hm⟩ := ht.cross_sign
  refine ⟨m + ∑ u, ∑ v, extra u v, ?_⟩
  simp only [step, Finset.sum_add_distrib, ← Finset.mul_sum, cs, hm, Nat.mul_add, add_assoc]

end FQHEResearch.JainA08Graph
