import FQHEResearch.StaticD03Labelled
import FQHEResearch.StaticD03Shuffles

/-! Tensor decomposition by a disjoint orbital tag. This lemma operates
on labelled products, before either statistics projection. -/

namespace FQHEResearch.StaticD03.Sphere
open Equiv
noncomputable section

variable {S T U : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] [DecidableEq U]
variable (g : U → ℝ) (K : Two U → Two U → ℝ)

def overlap (x y : S → U) := ∏ i, idle g (x i) (y i)

def blockTags (D : U → Bool) :=
  ∀ a b, K a b ≠ 0 → D a.1 = D a.2 ∧ D a.1 = D b.1 ∧ D a.2 = D b.2

theorem active_piece {x y : S → U} {i j : S} (h : piece g K x y i j ≠ 0) :
    K (x i, x j) (y i, y j) ≠ 0 ∧ ∀ k, k ≠ i → k ≠ j → x k = y k := by
  unfold piece at h
  split_ifs at h with he
  · exact (h rfl).elim
  refine ⟨left_ne_zero_of_mul h,fun k hki hkj => ?_⟩
  by_contra hne
  apply right_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [other, idle, hki, hkj, hne])

theorem preserve_of_ne (D : U → Bool) (hk : blockTags K D) (x y : S ⊕ T → U)
    (hx : ∀ i, D (x i) = tag i) (hy : ∀ i, D (y i) = tag i) (σ : Perm (S ⊕ T))
    (he : labelled g K x (y ∘ σ) ≠ 0) : preserve σ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp he).1
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨h₁,h₂⟩ := active_piece g K hj
  obtain ⟨_,ha,hb⟩ := hk _ _ h₁
  intro k
  rw [← hy, ← hx]
  by_cases hki : k = i
  · subst k
    exact ha.symm
  by_cases hkj : k = j
  · subst k
    exact hb.symm
  exact congrArg D (h₂ k hki hkj).symm

theorem tensor_label (D : U → Bool) (hk : blockTags K D)
    (x y : S → U) (z w : T → U) (hx : ∀ i, D (x i) = true) (hz : ∀ j, D (z j) = false) :
    labelled g K (Sum.elim x z) (Sum.elim y w) =
      labelled g K x y * overlap g z w + labelled g K z w * overlap g x y := by
  let H := piece g K (Sum.elim x z) (Sum.elim y w)
  have h₁ (i j : S) : H (.inl i) (.inl j) = piece g K x y i j * overlap g z w := by
    simp [H, piece, Fintype.prod_sum_type, other, overlap, ite_mul, mul_assoc]
  have h₂ (i j : T) : H (.inr i) (.inr j) = piece g K z w i j * overlap g x y := by
    simp [H, piece, Fintype.prod_sum_type, other, overlap, ite_mul, mul_assoc, mul_comm,
      mul_left_comm]
  have h₃ (i : S) (j : T) : H (.inl i) (.inr j) = 0 := by
    by_contra hn
    have h := (hk _ _ (active_piece g K hn).1).1
    simp [hx, hz] at h
  have h₄ (i : T) (j : S) : H (.inr i) (.inl j) = 0 := by
    by_contra hn
    have h := (hk _ _ (active_piece g K hn).1).1
    simp [hx, hz] at h
  change (∑ i, ∑ j, H i j) / 2 = _
  simp only [Fintype.sum_sum_type, h₁, h₂, h₃, h₄, Finset.sum_const_zero, zero_add, add_zero,
    ← Finset.sum_mul, labelled]
  ring

end
end FQHEResearch.StaticD03.Sphere