import FQHEResearch.StaticD06PairChoice
import FQHEResearch.StaticD06RealizeCells

/-! Simultaneous diagonalization by occupation cells of either edge
and their sum, on unrestricted labelled lifts. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

def Choice.energy (w : Choice) (p M : ℕ) (t : I) (F : Wave 4) :=
  w.eval (oscillatorContact p M (left t) F) (oscillatorContact p M (right t) F)

def Choice.block (w : Choice) (p M : ℕ) (t : I) (F : Wave 4) (a : Degrees) :=
  let z := readCell (left t) M a.1 a.2 F
  w.eval (cellCost p M a.1 a.2 z) (cellCost p M a.2 a.1 (reverseCell z))

variable {p M : ℕ} {t : I} {f : P 4} {F : Wave 4}

theorem Choice.blocks (w : Choice) (hm : p ≤ M) (hf : F ∈ Lifts M f) (t : I) :
    w.energy p M t F = ∑ a ∈ grid (M+4), w.block p M t F a := by
  rw [Choice.energy,contact_triangle hm hf,contact_triangle hm hf]
  conv => lhs; arg 3; rw [sum_swap_grid]
  simp only [Prod.fst_swap,Prod.snd_swap,cell_opposite]
  cases w <;> simp only [Choice.eval,Choice.block,Finset.sum_add_distrib]

theorem Choice.normal (w : Choice) {a : Degrees} (h : a ∈ allowed p M) (t : I) (F : Wave 4) :
    w.block p M t F (shift a) = w.cost p a.1 a.2 (sample t M a.1 a.2 F) := by
  obtain ⟨hj,hk⟩ := (show good p a from (Finset.mem_filter.mp h).2)
  dsimp only [Choice.block,shift,Choice.cost,sample]
  rw [cell_normal hj M _ t,cell_normal hk M _ t,root_swap M a.2 a.1]
  rfl

theorem Choice.partial (w : Choice) (p M : ℕ) (t : I) (F : Wave 4) :
    (∑ a ∈ allowed p M, w.cost p a.1 a.2 (sample t M a.1 a.2 F)) =
    ∑ a ∈ lifted p M, w.block p M t F a := by
  rw [sum_lifted]
  exact Finset.sum_congr rfl fun _ h => (w.normal h t F).symm

theorem Choice.bound (w : Choice) (hm : p ≤ M) (hf : F ∈ Lifts M f) (t : I) :
    (∑ a ∈ allowed p M, w.target p a.1 a.2 (coefficient M t f a)) ≤ w.energy p M t F := by
  rw [w.blocks hm hf]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (lifted_subset p M) ?_)
  · rw [← w.partial]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← sample_low t hf (mem_grid.mp (Finset.mem_filter.mp ha).1)]
    exact w.lower _ _ _ _
  · intro a _ _
    cases w
    · exact cell_nonneg _ _ _ _ _
    · exact cell_nonneg _ _ _ _ _
    · exact add_nonneg (cell_nonneg _ _ _ _ _) (cell_nonneg _ _ _ _ _)

theorem Choice.exact_formula (w : Choice) (hm : p ≤ M) (hf : F ∈ Lifts M f)
    (hs : Supported p M t F) :
    w.energy p M t F = ∑ a ∈ allowed p M, w.cost p a.1 a.2 (sample t M a.1 a.2 F) := by
  rw [w.blocks hm hf,w.partial]
  symm
  refine Finset.sum_subset (lifted_subset _ _) fun a ha hn => ?_
  have he : reverseCell 0 = 0 := rfl
  cases w <;> simp only [Choice.block,Choice.eval,hs a ha hn,he,cell_zero,zero_add]

end
end FQHEResearch.StaticD06
