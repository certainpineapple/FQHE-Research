import FQHEResearch.JainA09MonomialRows

/-! Paper I, §26. Saturation of the minimal sum of row shifts
forces all the lower rows, with freedom only at the last weight. -/

namespace FQHEResearch.JainA09RowCost
open FQHEResearch
open JainA05RankStability.Exterior JainA09MonomialRows
open Finset

variable {n l : ℕ}

def used (b : Fin n → Label) : Finset Label := univ.image b

theorem used_card {b : Fin n → Label} (hi : Function.Injective b) :
    (used b).card = n := by simp [used,card_image_of_injective _ hi]

theorem saturation (b : Fin n → Label) (hi : Function.Injective b)
    (L : Finset Label) (hl : ∀ a, a ∈ L ↔ ordinaryWeight a < l)
    (hs : (∑ i, ordinaryWeight (b i)) + (∑ a ∈ L, (l-ordinaryWeight a)) = n*l) :
    L ⊆ used b ∧ ∀ a ∈ used b, ordinaryWeight a ≤ l := by
  let S := used b
  let T := L ∪ S
  let f := fun a => if a ∈ S then l else 0
  let g := fun a => (if a ∈ S then ordinaryWeight a else 0) +
    (if a ∈ L then l-ordinaryWeight a else 0)
  have hle (a) (_ : a ∈ T) : f a ≤ g a := by
    unfold f g
    simp only [hl]
    split_ifs <;> omega
  have he : ∑ a ∈ T, f a = ∑ a ∈ T, g a := by
    have hS : T.filter (· ∈ S) = S := by ext; simp [T]; tauto
    have hL : T.filter (· ∈ L) = L := by ext; simp [T]; tauto
    unfold f g
    rw [sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,hS,hL,
      sum_const,smul_eq_mul,used_card hi]
    unfold S used
    rw [sum_image hi.injOn]
    exact hs.symm
  have heq := (sum_eq_sum_iff_of_le hle).mp he
  constructor
  · intro a ha
    have hh := heq a (mem_union_left S ha)
    change a ∈ S
    apply Classical.byContradiction
    intro hn
    simp [f,g,hn,ha] at hh
    have := (hl a).mp ha
    omega
  · intro a ha
    have hh := heq a (mem_union_right L ha)
    change a ∈ S at ha
    simp only [f,g,if_pos ha] at hh
    omega

theorem last_row {b : Fin n → Label} (hi : Function.Injective b)
    (L : Finset Label) (hl : ∀ a, a ∈ L ↔ ordinaryWeight a < l)
    (hc : L.card + 1 = n) (hs : L ⊆ used b ∧ ∀ a ∈ used b, ordinaryWeight a ≤ l) :
    ∃ a, ordinaryWeight a = l ∧ used b = insert a L := by
  obtain ⟨a,ha,hn⟩ := exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨hs.1,by intro h; rw [h,used_card hi] at hc; omega⟩)
  refine ⟨a, le_antisymm (hs.2 a ha) (le_of_not_gt (mt (hl a).mpr hn)), ?_⟩
  exact (eq_of_subset_of_card_le (insert_subset ha hs.1)
    (by rw [used_card hi,card_insert_of_not_mem hn,hc])).symm

end FQHEResearch.JainA09RowCost
