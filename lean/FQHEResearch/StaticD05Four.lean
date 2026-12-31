import FQHEResearch.StaticD05Splice

/-! Four-body inclusion-exclusion in labelled coordinates. At small p
each matching and each single edge has zero static energy. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03 StaticD03.Plane
noncomputable section

variable {p M : ℕ} {x : P 4}

def within (p : ℕ) (t : Fin 7) (G : Wave 4) : ℝ :=
  ∑ e, if Inside t e then pair p e G else 0

def cluster (p M : ℕ) (t : Fin 7) (x : P 4) := minimum (within p t) (Lifts M x)

def connectedFour (p M : ℕ) (x : P 4) :=
  joined p M x - (∑ t : Fin 7, if t.val < 4 then cluster p M t x else 0) +
    ∑ e : Fin 6, onePair (ends e).1 (ends e).2 p M x

theorem within_nonneg (p : ℕ) (t : Fin 7) (G : Wave 4) : 0 ≤ within p t G := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact contact_nonneg _ _ _
  · exact le_rfl

theorem matching : ∀ t : Fin 7, 4 ≤ t.val → ∃ e f,
    Apart (ends e).1 (ends e).2 (ends f).1 (ends f).2 ∧
    ∀ i, Inside t i → i = e ∨ i = f := by
  unfold Apart
  decide

theorem matching_zero (hp : p = 1 ∨ p = 2) (hx : Relative 4 M x) (hs : Physical p x)
    (t : Fin 7) (ht : 4 ≤ t.val) : cluster p M t x = 0 := by
  obtain ⟨e,f,ha,hcover⟩ := matching t ht
  obtain ⟨G,hG,he,hf⟩ := disjoint_zero hx (distinct e) (distinct f) ha
    (small_factor hp hs (distinct e)) (small_factor hp hs (distinct f))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at he hf
  have hz : within p t G = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rcases hcover i hi with rfl|rfl
      · exact he
      · exact hf
    · rfl
  exact (minimum_eq hG (fun Y _ => hz.le.trans (within_nonneg p t Y))).trans hz

theorem small_connected (hp : p = 1 ∨ p = 2) (hx : Relative 4 M x) (hs : Physical p x) :
    connectedFour p M x = joined p M x - ∑ t, cluster p M t x := by
  have h (e : Fin 6) : onePair (ends e).1 (ends e).2 p M x = 0 := by
    have he := pair_zero (distinct e) hx (small_factor hp hs (distinct e))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at he
  simp only [connectedFour,h,Finset.sum_const_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with ht
  · rfl
  · exact (matching_zero hp hx hs t (by omega)).symm

end
end FQHEResearch.StaticD05.Four
