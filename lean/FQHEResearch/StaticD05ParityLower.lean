import FQHEResearch.StaticD06Theorem

/-! Both parity limits in D.44 are strictly positive for every p ≥ 3.
Interleaving gives a lower bound on every sufficiently large block. -/

namespace FQHEResearch.StaticD05
open StaticD06 Filter
noncomputable section

theorem predictions_pos {p : ℕ} (hp : 3 ≤ p) :
    0 < prediction p 0 ∧ 0 < prediction p 1 := by
  rcases (show p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ 7 ≤ p by omega) with
    rfl | rfl | rfl | rfl | h
  · norm_num [predictions_three.1,predictions_three.2]
  · norm_num [two_ninths_even,two_ninths_odd]
  · norm_num [predictions_five.1,predictions_five.2]
  · norm_num [predictions_six.1,predictions_six.2]
  have hs := scale_pos p
  rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with he | he
  · rw [(predictions_even h he).1,(predictions_even h he).2]
    constructor <;> positivity
  rw [(predictions_odd h he).1,(predictions_odd h he).2]
  constructor <;> positivity

def barrier (p : ℕ) := min (prediction p 0) (prediction p 1) / 2

theorem barrier_pos {p : ℕ} (hp : 3 ≤ p) : 0 < barrier p :=
  half_pos (lt_min (predictions_pos hp).1 (predictions_pos hp).2)

theorem four_lower {p : ℕ} (hp : 3 ≤ p) :
    ∀ᶠ M in atTop, barrier p < width (planarValues p M) := by
  have h : barrier p < min (prediction p 0) (prediction p 1) :=
    half_lt_self (lt_min (predictions_pos hp).1 (predictions_pos hp).2)
  obtain ⟨h₀,h₁⟩ := planar_limits hp
  obtain ⟨N₀,a⟩ := eventually_atTop.1 (h₀.eventually (lt_mem_nhds (h.trans_le (min_le_left _ _))))
  obtain ⟨N₁,b⟩ := eventually_atTop.1 (h₁.eventually (lt_mem_nhds (h.trans_le (min_le_right _ _))))
  filter_upwards [eventually_ge_atTop (2*(N₀+N₁))] with M hM
  rcases (show M = 2*(M/2)+0 ∨ M = 2*(M/2)+1 by omega) with he | he
  · rw [he]; exact a (M/2) (by omega)
  rw [he]; exact b (M/2) (by omega)

theorem nonvanishing {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ M in atTop, c < w M) : ¬ Tendsto w atTop (nhds 0) := by
  intro ht
  obtain ⟨_,ha,hb⟩ := (h.and (ht.eventually (gt_mem_nhds hc))).exists
  exact (lt_asymm ha hb)

theorem four_persistent {p : ℕ} (hp : 3 ≤ p) :
    ¬ Tendsto (fun M => width (planarValues p M)) atTop (nhds 0) :=
  nonvanishing (barrier_pos hp) (four_lower hp)

end
end FQHEResearch.StaticD05
