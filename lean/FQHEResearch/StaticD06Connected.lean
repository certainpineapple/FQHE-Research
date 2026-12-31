import FQHEResearch.StaticD06Simultaneous

/-! The connected operator is defined by labelled inclusion-exclusion
(D.14). Subtracting the six independent minima is useful for comparison
but is not part of the definition of a contact. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

def oscPart (p M : ℕ) (t : Fin 7) (F : Wave 4) :=
  ∑ e, if Inside t e then oscillatorContact p M e F else 0

def oscTotal (p M : ℕ) (F : Wave 4) := ∑ e, oscillatorContact p M e F

def oscCut (p M : ℕ) (x : P 4) (t : Fin 7) := minimum (oscPart p M t) (Lifts M x)
def oscFull (p M : ℕ) (x : P 4) := minimum (oscTotal p M) (Lifts M x)

def oscConnected (p M : ℕ) (x : P 4) := oscFull p M x -
  (∑ t : Fin 7, if t.val < 4 then oscCut p M x t else 0) + ∑ e, singleValue p M e x

def edgeGap (p M : ℕ) (x : P 4) (e : Edge) (F : Wave 4) :=
  oscillatorContact p M e F - singleValue p M e x

def partGap (p M : ℕ) (x : P 4) (t : Fin 7) (F : Wave 4) :=
  ∑ e, if Inside t e then edgeGap p M x e F else 0

def totalGap (p M : ℕ) (x : P 4) (F : Wave 4) := ∑ e, edgeGap p M x e F

def cutGap (p M : ℕ) (x : P 4) (t : Fin 7) := minimum (partGap p M x t) (Lifts M x)
def fullGap (p M : ℕ) (x : P 4) := minimum (totalGap p M x) (Lifts M x)

variable {p M : ℕ} {x : P 4} {F : Wave 4}

theorem gap_nonneg (hf : F ∈ Lifts M x) (p : ℕ) (e : Edge) :
    0 ≤ edgeGap p M x e F :=
  sub_nonneg.mpr (minimum_le (fun _ _ => oscillator_nonneg _ _ _ _) hf)

theorem partGap_nonneg (hf : F ∈ Lifts M x) (p : ℕ) (t : Fin 7) :
    0 ≤ partGap p M x t F := by
  refine Finset.sum_nonneg fun e _ => ?_
  split
  · exact gap_nonneg hf p e
  · exact le_rfl

theorem totalGap_nonneg (hf : F ∈ Lifts M x) (p : ℕ) :
    0 ≤ totalGap p M x F := Finset.sum_nonneg fun e _ => gap_nonneg hf p e

theorem minimum_shift {V : Type*} {q r : V → ℝ} {S : Set V} {a : ℝ} (hn : S.Nonempty)
    (hr : ∀ y ∈ S, 0 ≤ r y) (he : ∀ y, r y = q y - a) (ha : 0 ≤ a) :
    minimum r S = minimum q S - a := by
  have hq : ∀ y ∈ S, 0 ≤ q y := by
    intro y hy
    have h := hr y hy
    rw [he] at h
    exact ha.trans (sub_nonneg.mp h)
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    refine le_minimum hn fun y hy => ?_
    rw [← le_sub_iff_add_le,← he]
    exact minimum_le hr hy
  · refine le_minimum hn fun y hy => ?_
    rw [he]
    exact sub_le_sub_right (minimum_le hq hy) _

theorem singleValue_nonneg (hx : Relative 4 M x) (p : ℕ) (e : Edge) :
    0 ≤ singleValue p M e x :=
  le_minimum ⟨_,lowest_mem hx⟩ fun _ _ => oscillator_nonneg _ _ _ _

theorem fullGap_eq (hx : Relative 4 M x) (p : ℕ) :
    fullGap p M x = oscFull p M x - ∑ e, singleValue p M e x :=
  minimum_shift ⟨_,lowest_mem hx⟩ (fun _ h => totalGap_nonneg h p)
    (fun _ => by simp only [totalGap,edgeGap,oscTotal,Finset.sum_sub_distrib])
    (Finset.sum_nonneg fun e _ => singleValue_nonneg hx p e)

theorem cutGap_eq (hx : Relative 4 M x) (p : ℕ) (t : Fin 7) :
    cutGap p M x t = oscCut p M x t - ∑ e, if Inside t e then singleValue p M e x else 0 := by
  refine minimum_shift ⟨_,lowest_mem hx⟩ (fun _ h => partGap_nonneg h p t) ?_ ?_
  · intro Y
    rw [partGap,oscPart,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp [edgeGap]
  · refine Finset.sum_nonneg fun e _ => ?_
    split
    · exact singleValue_nonneg hx p e
    · exact le_rfl

end
end FQHEResearch.StaticD06
