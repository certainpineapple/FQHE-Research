import FQHEResearch.LaughlinE02Matrix

/-! Exact factorization of the test matrix through the physical cut. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

theorem sum_pairs {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]

theorem sum_physical (hB : N ≤ B) (hc : B ≤ flux 2 N+1)
    (e : Layout N a b) (p q : Label a A d) (σ τ : Perm (Fin N)) :
    ∑ x : Orb 2 a A d, ∑ y : Orb 2 b B d,
      select p x.val *
        (if pair σ τ = join e x.val (flip (flux 2 N) y.val) then parity σ * parity τ else 0)
          * southTest N q y.val =
      parity σ * parity τ * (select p (localA e σ τ) * southTest N q (localB e σ τ)) := by
  by_cases h : select p (localA e σ τ) * southTest N q (localB e σ τ) = 0
  · rw [h, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    split
    · next he =>
      obtain ⟨hx, hy⟩ := (match_pair e σ τ x y hc).mp he
      rw [← hx, ← hy, mul_comm (select _ _), mul_assoc, h, mul_zero]
    · rw [mul_zero, zero_mul]
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := supported_pair hB p q e σ τ h
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · rw [if_pos ((match_pair _ _ _ _ _ hc).mpr ⟨hu, hv⟩), hu, hv]
      ring
    · intro y _ hy
      have hn : ¬ pair σ τ = join e u.val (flip (flux 2 N) y.val) :=
        fun he => hy (Subtype.ext (((match_pair _ _ _ _ _ hc).mp he).2.symm.trans hv))
      rw [if_neg hn, mul_zero, zero_mul]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    have hn : ¬ pair σ τ = join e x.val (flip (flux 2 N) y.val) :=
      fun he => hx (Subtype.ext (((match_pair _ _ _ _ _ hc).mp he).1.symm.trans hu))
    rw [if_neg hn, mul_zero, zero_mul]
  · simp

theorem physical_product (e : Layout N a b) (hB : N ≤ B) (hc : B ≤ flux 2 N+1)
    (p q : Label a A d) :
    (northMatrix a A d * block e 2 A B d * southMatrix N a A b B d) p q =
      entry p q (mixed e (U N A) (V N A)) := by
  rw [mul_apply]
  simp only [mul_apply, Finset.sum_mul, northMatrix, block, southMatrix, of_apply,
    delta_two, Finset.mul_sum]
  rw [Finset.sum_comm, sum_pairs]
  simp only [mixed, map_sum, entry_signed, entry_physical,
    sum_physical hB hc e p q]

end FQHEResearch.Laughlin.Boson
