import FQHEResearch.StaticD06Stationary
import FQHEResearch.StaticD06Connected
import FQHEResearch.StaticD06OscBounds

/-! The independent contacts are removed by translating each edge
by its own minimizing lift. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

variable {p M : ℕ} {x : P 4} {F G : Wave 4} {e : Edge}

def Optimal (p M : ℕ) (x : P 4) (e : Edge) (F : Wave 4) :=
  F ∈ Lifts M x ∧ singleValue p M e x = oscillatorContact p M e F

theorem optimal_family (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p x) (hx : Relative 4 M x) :
    ∃ Y : Edge → Wave 4, ∀ e, Optimal p M x e (Y e) :=
  by
    choose Y hY he using single_attained hp hm hs hx
    exact ⟨Y,fun e => ⟨hY e,he e⟩⟩

theorem high_smul (hg : G ∈ Lifts M 0) (z : ℂ) : z • G ∈ Lifts M 0 := by
  refine ⟨?_,fun s => ?_⟩
  · rw [Pi.smul_apply,hg.1,smul_zero]
  · rw [Pi.smul_apply,← C_mul']
    exact (hg.2 s).scale z

theorem Optimal.plus (h : Optimal p M x e F) (hg : G ∈ Lifts M 0) :
    edgeGap p M x e (F+G) = oscillatorContact p M e G := by
  rw [edgeGap,h.2]
  refine stationary _ (oscillator_nonneg _ _ _ _) (contact_line p M e F G) ?_
  intro t
  rw [← h.2]
  exact minimum_le (fun _ _ => oscillator_nonneg _ _ _ _) (lifts_add h.1 (high_smul hg _))

theorem Optimal.minus (h : Optimal p M x e F) (hg : G ∈ Lifts M x) :
    oscillatorContact p M e (G-F) = edgeGap p M x e G := by
  have he := h.plus (lifts_diff hg h.1)
  rw [add_comm F,sub_add_cancel] at he
  exact he.symm

end
end FQHEResearch.StaticD06
