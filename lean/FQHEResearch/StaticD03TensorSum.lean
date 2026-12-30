import FQHEResearch.StaticD03Leading
import FQHEResearch.StaticD03TensorLabel

/-! Exchange sums of the tensor-labelled kernel and the diagonal
orbital contraction. Repeated bosonic orbitals contribute their
stabilizer order. -/

namespace FQHEResearch.StaticD03.Sphere
open Equiv
noncomputable section

variable {S T U : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] [DecidableEq U]

def entry (p : ℕ) (g : U → ℝ) (K : Two U → Two U → ℝ) (x y : S → U) :=
  occupation p (labelled g K) x y

theorem factor_entry (p : ℕ) (g : U → ℝ) (D : U → Bool)
    (K : Two U → Two U → ℝ) (hk : blockTags K D) (x y : S → U) (z w : T → U)
    (hx : ∀ i, D (x i) = true) (hy : ∀ i, D (y i) = true)
    (hz : ∀ i, D (z i) = false) (hw : ∀ i, D (w i) = false) :
    entry p g K (Sum.elim x z) (Sum.elim y w) =
      entry p g K x y * signedSum p (overlap g) z w +
      entry p g K z w * signedSum p (overlap g) x y := by
  have hl (i) : D (Sum.elim x z i) = tag i := by cases i <;> simp [tag, hx, hz]
  have hr (i) : D (Sum.elim y w i) = tag i := by cases i <;> simp [tag, hy, hw]
  have hd (σ : Perm S) (τ : Perm T) :
      Sum.elim y w ∘ bothPerm (σ,τ) = Sum.elim (y ∘ σ) (w ∘ τ) := by
    funext i
    cases i <;> rfl
  simp only [entry, occupation_eq _ (labelled_invariant _ _), signedSum]
  rw [sum_preserving p (fun σ => labelled g K (Sum.elim x z) (Sum.elim y w ∘ σ))
    (preserve_of_ne g K D hk _ _ hl hr), mul_comm (∑ τ : Perm T, character p τ * labelled g K z (w ∘ τ))]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hd, tensor_label g K D hk _ _ _ _ hx hz]
  ring

omit [DecidableEq S] in
theorem overlap_eq (g : U → ℝ) (x y : S → U) :
    overlap g x y = if x = y then ∏ i, g (x i) else 0 := by
  classical
  split_ifs with he
  · subst y
    simp [overlap, idle]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [idle,hi])

theorem metric_sum {s l : ℕ} {ι : Type} [DecidableEq ι]
    (u : ι → Chart.Word s) (hu : Chart.Separated l u) (t : ℝ) (i j : ι) :
    signedSum (l+1) (overlap (fun o => Chart.normSq o t)) (u i) (u j) =
      if i = j then Chart.metric (u i) t else 0 := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl, signedSum, Chart.metric, Chart.repetitions, Fintype.card_subtype,
      ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [overlap_eq]
    by_cases h : u i ∘ σ = u i
    · rw [if_pos h, if_pos h.symm]
      have hp : character (l+1) σ = 1 := (hu i i σ h).2
      rw [hp, one_mul]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hs : u i ≠ u j ∘ σ := fun h => he (hu j i σ h.symm).1.symm
    rw [overlap_eq, if_neg hs, mul_zero]

end
end FQHEResearch.StaticD03.Sphere