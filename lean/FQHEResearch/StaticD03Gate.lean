import FQHEResearch.StaticD03Kernels

/-! Orthogonal angular frequencies and spectator labels. -/

namespace FQHEResearch.StaticD03.Chart
open Filter
noncomputable section

variable {U L : Type} [DecidableEq L]

theorem Good.gate {K : ℝ → U → U → ℝ} (h : Good K)
    (label : U → L) (weight : ℝ → L → ℝ)
    (hp : ∀ l, ∀ᶠ n : ℕ in atTop, 0 ≤ weight (1/n) l) :
    Good (fun t u v => K t u v * if label u = label v then weight t (label u) else 0) := by
  classical
  intro ι _ u
  let S := Finset.univ.image (label ∘ u)
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ l ∈ S, 0 ≤ weight (1/n) l :=
    (eventually_all_finset S).mpr fun l _ => hp l
  filter_upwards [h₁, h ι u] with n hn hk x
  let y := fun l i => if label (u i) = l then x i else 0
  refine le_trans (Finset.sum_nonneg (s := S) (fun l hl => mul_nonneg (hn l hl)
    (hk (y l)))) (le_of_eq ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem (label (u i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  · dsimp [y]
    by_cases he : label (u i) = label (u j)
    · simp [he]
      ring
    · simp [he, Ne.symm he]
  · intro l _ hl
    simp [y, Ne.symm hl]

theorem Good.const_one : Good (fun (_ : ℝ) (_ _ : U) => (1:ℝ)) := by
  intro ι _ _
  filter_upwards with n x
  rw [Finset.sum_comm]
  simpa only [sq, Finset.sum_mul, Finset.mul_sum, mul_one] using sq_nonneg (∑ i, x i)

end
end FQHEResearch.StaticD03.Chart