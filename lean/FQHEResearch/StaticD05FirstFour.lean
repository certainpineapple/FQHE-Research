import FQHEResearch.StaticD05ParityLower
import FQHEResearch.StaticD06Bridge

/-! D.25 and the first persistent order for p ≥ 3, using the same
D.14 Gaussian Rayleigh diameter at every particle number. -/

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane Filter
noncomputable section

variable {p n M : ℕ}

theorem no_pairs (hn : n < 2) (x : P n) : connected p M x = 0 := by
  have he : subsets n = ∅ := by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
  simp [connected,he]

theorem two_cutoff (hp : 1 ≤ p) (hM : p-1 ≤ M) (x : P 2) (hx : Relative 2 M x) :
    connected p M x = 0 := by
  rw [two,connected_two_zero hp hM hx]

theorem three_cutoff (hM : 3*p+8 ≤ M) (x : P 3) (hx : Relative 3 M x) :
    connected p M x = 0 := by
  rw [three,connected_three_zero hM hx]

theorem four_exponential (hp : p = 1 ∨ p = 2) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ M : ℕ in atTop,
      sSup ((fun x => |connected p M x|) '' units 4 p M) ≤ K * Real.exp (-c*M) := by
  obtain ⟨c,K,hc,hK,h⟩ := Four.integral_decay hp
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [h] with M hM
  rw [funext (four p M)]
  exact hM

theorem lower_zero (hp : 1 ≤ p) (hn : n < 4) (hM : 3*p+8 ≤ M) : width n p M = 0 := by
  apply zero_diameter
  rcases (show n < 2 ∨ n = 2 ∨ n = 3 by omega) with h | rfl | rfl
  · exact fun x _ => no_pairs h x
  · exact fun x hx => two_cutoff hp (by omega) x hx.1
  · exact fun x hx => three_cutoff hM x hx.1

theorem fourth_zero (hp : p = 1 ∨ p = 2) : Tendsto (width 4 p) atTop (nhds 0) := by
  apply (Four.integral_width_zero hp).congr'
  exact Eventually.of_forall fun M => by rw [width,funext (four p M)]; rfl

theorem below_first (hp : 1 ≤ p) (hn : n < firstOrder p) :
    Tendsto (width n p) atTop (nhds 0) := by
  unfold firstOrder at hn
  by_cases h : n < 4
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (3*p+8)] with M hM
    exact (lower_zero hp h hM).symm
  have he : n = 4 := by split_ifs at hn <;> omega
  subst n
  exact fourth_zero (by split_ifs at hn <;> omega)

theorem fourth_lower (hp : 3 ≤ p) : ∀ᶠ M in atTop, barrier p < width 4 p M := by
  filter_upwards [four_lower hp,eventually_ge_atTop p] with M hM hm
  rw [StaticD06.sector_width hp hm]
  exact hM

theorem first_four (hp : 3 ≤ p) : IsLeast {n | persistent p n} 4 := by
  refine ⟨nonvanishing (barrier_pos hp) (fourth_lower hp),?_⟩
  intro n hn
  by_contra! h
  exact hn (below_first (by omega : 1 ≤ p) (by rw [firstOrder,if_neg (by omega)]; exact h))

end
end FQHEResearch.StaticD05.Sector
