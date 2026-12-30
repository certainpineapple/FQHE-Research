import FQHEResearch.LaughlinE02Independent
import FQHEResearch.LaughlinE01Physical

/-! Strict positivity and equality in (X.3). At least one of the two
windows contains at most N−1 orbitals. The other contains N or more. -/

open Matrix
open scoped ComplexOrder
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

/-- Positive definiteness, explicitly as a strict Hermitian quadratic form. -/
theorem gram_positive (e : Layout N a b) (hA : A ≤ N-1) (c : Label a A d → ℂ)
    (hc : c ≠ 0) : 0 < dotProduct (star c) (gram e A d *ᵥ c) := by
  let w := (features e A d)ᴴ *ᵥ c
  have he : star w = star c ᵥ* features e A d := by
    unfold w
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [gram, ← mulVec_mulVec, dotProduct_mulVec, ← he]
  exact lt_of_le_of_ne (dotProduct_star_self_nonneg w)
    (Ne.symm (mt dotProduct_star_self_eq_zero.mp (features_injective e hA c hc)))

theorem gram_rank (e : Layout N a b) (hA : A ≤ N-1) (d : ℤ) :
    (gram e A d).rank = count a (width 2 a A) d := by
  classical
  apply le_antisymm (rank_le_card_height _)
  change Fintype.card (Label a A d) ≤ _
  rw [← rank_one (R := ℂ)]
  apply rank_ker_le
  intro c hc
  rw [one_mulVec]
  by_contra hn
  have h := gram_positive e hA c hn
  rw [hc, dotProduct_zero] at h
  exact lt_irrefl _ h

theorem block_rank_short (e : Layout N a b) (hA : A ≤ N-1) (hc : A+B = flux 2 N + 1)
    (d : ℤ) : (block e 2 A B d).rank = count a (width 2 a A) d := by
  have hB : N ≤ B := by unfold flux at hc; omega
  apply le_antisymm (block_left e (by decide) A B d)
  rw [← gram_rank e hA, gram_factor e hA hB (by omega), rank_scalar _ _ (parity_ne _)]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- E02 for arbitrary layouts, particle sectors, cuts and integer offsets. -/
theorem block_rank_eq (e : Layout N a b) (hc : A+B = flux 2 N + 1) (d : ℤ) :
    (block e 2 A B d).rank = min (count a (width 2 a A) d) (count b (width 2 b B) d) := by
  apply le_antisymm (block_rank_le e (by decide) hc d)
  by_cases hA : A ≤ N-1
  · rw [block_rank_short e hA hc]
    exact min_le_left _ _
  have hB : B ≤ N-1 := by unfold flux at hc; omega
  rw [← rank_opposite e hc, block_rank_short (opposite e) hB ((Nat.add_comm B A).trans hc)]
  exact min_le_right _ _

theorem amplitudes_rank_eq (e : Layout N a b) (hc : A+B = flux 2 N+1)
    {u : Occupation 2 a A d → ℂ} {v : Occupation 2 b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (amplitudes e u v).rank = min (count a (width 2 a A) d) (count b (width 2 b B) d) := by
  rw [amplitudes_rank e hc hu hv, block_rank_eq e hc]

theorem density_rank_eq (e : Layout N a b) (hc : A+B = flux 2 N+1)
    {u : Occupation 2 a A d → ℂ} {v : Occupation 2 b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (density e u v).rank = min (count a (width 2 a A) d) (count b (width 2 b B) d) := by
  rw [density_rank e hc hu hv, block_rank_eq e hc]

end FQHEResearch.Laughlin.Boson
