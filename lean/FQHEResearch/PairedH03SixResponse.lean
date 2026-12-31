import FQHEResearch.PairedH03SixPaint
import FQHEResearch.PairedH03SixSort

/-! Every local coloring either vanishes or has one of the two
calculated symmetrized values. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {e : Fin 6 ↪ I} {f g : I → R} {w v x y : R}

def options (z w v x y P : R) :=
  P = 0 ∨ P = local3 z w v x y + local3 z w v y x ∨
    P = local4 z w v x y + local4 z w v y x

theorem sorted_response (z : R) (h : Reads e f w v x y) (k : Reads e g w v y x)
    (hB : B ⊆ six e) (hc : 3 ≤ B.card)
    (ha : e 0 ∉ B) (hb : e 1 ∈ B) (hd : e 2 ∉ B) (hg : e 3 ∈ B) :
    options z w v x y (paint z f (six e) B + paint z g (six e) B) := by
  rcases classify hB hc ha hb hd hg with rfl|rfl|rfl
  · exact Or.inr (Or.inl (by rw [paint_three h,paint_three k]))
  · exact Or.inr (Or.inr (by rw [paint_four h,paint_four k]))
  exact Or.inr (Or.inl (by rw [← six_reorder e 4 5,paint_three h.last,paint_three k.last,add_comm]))

theorem second_response (z : R) (h : Reads e f w v x y) (k : Reads e g w v y x)
    (hB : B ⊆ six e) (hc : 3 ≤ B.card) (ha : e 0 ∉ B) (hb : e 1 ∈ B) :
    options z w v x y (paint z f (six e) B + paint z g (six e) B) := by
  by_cases hd : e 2 ∈ B ↔ e 3 ∈ B
  · have hz : (2:Fin 6) ≠ 3 := by decide
    left
    rw [same_color z hz hB hd ((h 2).trans (h 3).symm),
      same_color z hz hB hd ((k 2).trans (k 3).symm),zero_add]
  by_cases h2 : e 2 ∈ B
  · rw [← six_reorder e 2 3]
    apply sorted_response z h.two k.two (by rwa [six_reorder]) hc
    all_goals simp [reorder,Equiv.swap_apply_def,ha,hb,h2,show e 3 ∉ B by tauto]
  exact sorted_response z h k hB hc ha hb h2 (by tauto)

theorem response (z : R) (h : Reads e f w v x y) (k : Reads e g w v y x)
    (hB : B ⊆ six e) (hc : 3 ≤ B.card) :
    options z w v x y (paint z f (six e) B + paint z g (six e) B) := by
  by_cases hd : e 0 ∈ B ↔ e 1 ∈ B
  · have hz : (0:Fin 6) ≠ 1 := by decide
    left
    rw [same_color z hz hB hd ((h 0).trans (h 1).symm),
      same_color z hz hB hd ((k 0).trans (k 1).symm),zero_add]
  by_cases h0 : e 0 ∈ B
  · rw [← six_reorder e 0 1]
    apply second_response z h.one k.one (by rwa [six_reorder]) hc
    all_goals simp [reorder,Equiv.swap_apply_def,h0,show e 1 ∉ B by tauto]
  exact second_response z h k hB hc h0 (by tauto)

end FQHEResearch.PairedH03.Graph
