import FQHEResearch.LaughlinE02Pivot

/-! The pivot submatrix is triangular in the second moment.
All rows of the Gram factor are independent, including in degree zero. -/

open Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b A : ℕ} {d : ℤ}

def witness (e : Layout N a b) (hA : A ≤ N-1) (q : Label a A d) : Feature N a b :=
  (pivot hA q, fixed e (basePerm e))

theorem pivot_nonzero (e : Layout N a b) (hA : A ≤ N-1) (p q : Label a A d)
    (hm : moment (center p) ≤ moment (center q)) (σ : Perm (Fin N))
    (h : component e p (pivot hA q) (fixed e (basePerm e)) σ ≠ 0) :
    σ = basePerm e ∧ p = q := by
  unfold component at h
  split at h
  · next he =>
    have ht := right_ne_zero_of_mul h
    unfold select at ht
    split at ht
    · next hx =>
      have hg : mark (positions e σ (pivot hA q)) = mark (center p) := hx.2
      have hσ := pivot_min e hA q σ he ((moment_eq hg).trans_le hm)
      rw [hσ, pivot_center] at hg
      exact ⟨hσ, tag_injective hg.symm⟩
    · contradiction
  · contradiction

theorem pivot_diagonal (e : Layout N a b) (hA : A ≤ N-1) (q : Label a A d) :
    features e A d q (witness e hA q) = parity (basePerm e) := by
  rw [features, of_apply, Finset.sum_eq_single (basePerm e)]
  · simp [component, witness, pivot_center, select, tag, center_lt q]
  · intro σ _ hσ
    by_contra hn
    exact hσ (pivot_nonzero e hA q q le_rfl σ hn).1
  · simp

theorem pivot_off (e : Layout N a b) (hA : A ≤ N-1) (p q : Label a A d)
    (hm : moment (center p) ≤ moment (center q)) (hne : p ≠ q) :
    features e A d p (witness e hA q) = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  by_contra hn
  exact hne (pivot_nonzero e hA p q hm σ hn).2

theorem features_injective (e : Layout N a b) (hA : A ≤ N-1)
    (c : Label a A d → ℂ) (hc : c ≠ 0) : (features e A d)ᴴ *ᵥ c ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun p => c p ≠ 0)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hc
  have hs : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨q,hq,hm⟩ := Finset.exists_max_image S (fun t => moment (center t)) hs
  intro h
  have hz := congrFun h (witness e hA q)
  simp only [mulVec, dotProduct, conjTranspose_apply, Pi.zero_apply] at hz
  rw [Finset.sum_eq_single q] at hz
  · rw [pivot_diagonal] at hz
    exact mul_ne_zero (star_ne_zero.mpr (parity_ne _)) (Finset.mem_filter.mp hq).2 hz
  · intro t ht htq
    by_cases hc' : c t = 0
    · rw [hc', mul_zero]
    · rw [pivot_off e hA t q (hm _ (Finset.mem_filter.mpr ⟨ht, hc'⟩)) htq, star_zero,
        zero_mul]
  · simp

end FQHEResearch.Laughlin.Boson
