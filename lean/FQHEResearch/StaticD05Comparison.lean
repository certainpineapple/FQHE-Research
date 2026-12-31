import FQHEResearch.StaticD05Assemble
import FQHEResearch.StaticD05Localize

/-! Take infima separately in the synthesized upper bound. Combining
the two directions controls the connected form by a multiple of the
bare energy on its own input. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03 StaticD03.Plane
noncomputable section

theorem le_sum_minima {I V : Type*} (q : I → V → ℝ) {S : Set V} (hn : S.Nonempty)
    (A : Finset I) (r : ℝ) (h : ∀ F : I → V, (∀ i, F i ∈ S) → r ≤ ∑ i ∈ A, q i (F i)) :
    r ≤ ∑ i ∈ A, minimum (q i) S := by
  classical
  induction A using Finset.induction_on generalizing r with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    simpa using h (fun _ => x) (fun _ => hx)
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,← sub_le_iff_le_add]
    apply le_minimum hn
    intro x hx
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    apply ih
    intro F hF
    have ht (j) : Function.update F i x j ∈ S := by
      by_cases he : j = i
      · subst j; rwa [Function.update_self]
      · simpa [he] using hF j
    have hu := h _ ht
    rw [Finset.sum_insert hi,Function.update_self] at hu
    rw [sub_le_iff_le_add']
    refine hu.trans_eq (congrArg (q i x + ·) (Finset.sum_congr rfl ?_))
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

variable {p M : ℕ} {x : P 4}

theorem upper_comparison (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x)
    (hs : Physical p x) (hb : loss (M+1) (buffer p+1) < 1) :
    (1-loss (M+1) (buffer p+1)) * whole p M x ≤ ∑ t, piece p M x t :=
  le_sum_minima (part p M) ⟨_,lowest_mem hx⟩ _ _ (assemble hp hx hs hb)

theorem comparison (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x)
    (hs : Physical p x) (hb : loss (M+1) (buffer p+1) < 1) :
    |connected p M x| ≤ loss (M+1) (buffer p+1) * total p M (lowest x) := by
  have h0 : whole p M x ≤ total p M (lowest x) :=
    minimum_le (fun _ _ => total_pos _ _ _) (lowest_mem hx)
  rw [connected_eq hp hx hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left h0 (loss_nonneg _ _))
  rw [abs_le]
  exact ⟨by linarith only [lower_comparison hp hx hs],
    by linarith only [upper_comparison hp hx hs hb]⟩

end
end FQHEResearch.StaticD05.Four
