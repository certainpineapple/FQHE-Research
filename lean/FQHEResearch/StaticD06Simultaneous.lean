import FQHEResearch.StaticD06Diagonalize

/-! An exact infimum formula for the full spin lift. At no point do
we require strictly positive Schur complements. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05
noncomputable section

def Choice.value (w : Choice) (p M : ℕ) (t : I) (f : P 4) :=
  minimum (w.energy p M t) (Lifts M f)

variable {p M : ℕ} {f : P 4}

theorem Choice.minimize (w : Choice) (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p f)
    (hf : Relative 4 M f) (t : I) :
    ∃ F ∈ Lifts M f, w.value p M t f = w.energy p M t F ∧
      w.energy p M t F = ∑ a ∈ allowed p M, w.target p a.1 a.2 (coefficient M t f a) := by
  choose Z hz hc using fun a : Degrees => w.attain p a.1 a.2 (coefficient M t f a)
  obtain ⟨F,hF,hh,hr⟩ := realize_cells hp hs hf t Z (fun a _ => hz a)
  have he : w.energy p M t F =
      ∑ a ∈ allowed p M, w.target p a.1 a.2 (coefficient M t f a) := by
    rw [w.exact_formula hm hF hh]
    exact Finset.sum_congr rfl fun a ha => by rw [hr a ha,hc]
  refine ⟨F,hF,minimum_eq hF ?_,he⟩
  intro G hG
  exact he.le.trans (w.bound hm hG t)

theorem Choice.value_eq (w : Choice) (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p f)
    (hf : Relative 4 M f) (t : I) :
    w.value p M t f = ∑ a ∈ allowed p M, w.target p a.1 a.2 (coefficient M t f a) := by
  obtain ⟨_,_,h,g⟩ := w.minimize hp hm hs hf t
  exact h.trans g

def singleValue (p M : ℕ) (e : Edge) (f : P 4) :=
  minimum (oscillatorContact p M e) (Lifts M f)

theorem single_attained (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p f)
    (hf : Relative 4 M f) (e : Edge) :
    ∃ F ∈ Lifts M f, singleValue p M e f = oscillatorContact p M e F := by
  rcases all_edges e with h|h
  · obtain ⟨F,hF,he,_⟩ := Choice.first.minimize hp hm hs hf (chart e)
    exact ⟨F,hF,by rw [h]; exact he⟩
  · obtain ⟨F,hF,he,_⟩ := Choice.second.minimize hp hm hs hf (chart e)
    exact ⟨F,hF,by rw [h]; exact he⟩

theorem matching_value (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p f)
    (hf : Relative 4 M f) (t : I) :
    Choice.both.value p M t f - singleValue p M (left t) f - singleValue p M (right t) f =
      gridExtra p M f t := by
  change Choice.both.value p M t f - Choice.first.value p M t f -
    Choice.second.value p M t f = _
  simp only [Choice.value_eq _ hp hm hs hf,← Finset.sum_sub_distrib]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro a ha hn
  have hz : coefficient M t f a = 0 := Classical.byContradiction fun hnz =>
    hn (Finset.mem_filter.mpr ⟨ha,coefficient_parity hp hs ha hnz⟩)
  simp [hz,Choice.target,productMinimum_eq,pairMinimum_eq]

end
end FQHEResearch.StaticD06
