import FQHEResearch.StaticD06Tail
import FQHEResearch.StaticD06TwoNinths
import FQHEResearch.StaticD06Small
import FQHEResearch.StaticD06Middle
import FQHEResearch.StaticD06Stable

/-! The entire rational table preceding (D.41), computed from (D.44). -/

namespace FQHEResearch.StaticD06
noncomputable section

theorem WindowMax.peak_eq_of_bound {p ε a b : ℕ} {q : ℝ}
    (h : WindowMax p ε a b q) (hb : p ≤ 7 ∨ 8 / 45 ≤ q) : peak p ε = q := by
  refine peak_eq h.1 h.2.2.1 fun j k hjk => ?_
  by_cases hk : k ≤ 6
  · exact h.2.2.2 j k hjk hk
  · have hp := hjk.2.1
    exact (excess_tail p j (show 7 ≤ k by omega)).trans (hb.resolve_left (by omega))

theorem predictions_three :
    prediction 3 0 = 460 / 2527 ∧ prediction 3 1 = 2917 / 64099 := by
  unfold prediction
  rw [window_3_0.peak_eq_of_bound (.inl (by decide)),
    window_3_1.peak_eq_of_bound (.inl (by decide))]
  norm_num [scale, Nat.factorial]

theorem predictions_five :
    prediction 5 0 = 32925919 / 41862330 ∧ prediction 5 1 = 32925919 / 41862330 := by
  unfold prediction
  rw [window_5_0.peak_eq_of_bound (.inl (by decide)),
    window_5_1.peak_eq_of_bound (.inl (by decide))]
  norm_num [scale, Nat.factorial]

theorem predictions_six :
    prediction 6 0 = 2600 / 1141 ∧ prediction 6 1 = 415782599808 / 307556312987 := by
  unfold prediction
  rw [window_6_0.peak_eq_of_bound (.inl (by decide)),
    window_6_1.peak_eq_of_bound (.inl (by decide))]
  norm_num [scale, Nat.factorial]

theorem odd_windows {p : ℕ} (hp : 7 ≤ p) (he : p % 2 = 1) :
    WindowMax p 0 0 2 (47500101535 / 109987338786) ∧
    WindowMax p 1 0 2 (47500101535 / 109987338786) := by
  rcases (show p = 7 ∨ p = 9 ∨ 11 ≤ p by omega) with rfl | rfl | h
  · exact ⟨window_7_0, window_7_1⟩
  · exact ⟨window_9_0, window_9_1⟩
  · exact ⟨window_11_0.transfer le_rfl h he, window_11_1.transfer le_rfl h he⟩

theorem even_windows {p : ℕ} (hp : 7 ≤ p) (he : p % 2 = 0) :
    WindowMax p 0 1 1 (2080 / 3423) ∧
    WindowMax p 1 1 3 (80269201736 / 237404127415) := by
  rcases (show p = 8 ∨ p = 10 ∨ 11 ≤ p by omega) with rfl | rfl | h
  · exact ⟨window_8_0, window_8_1⟩
  · exact ⟨window_10_0, window_10_1⟩
  · exact ⟨window_12_0.transfer (by decide) h he, window_12_1.transfer (by decide) h he⟩

theorem predictions_odd {p : ℕ} (hp : 7 ≤ p) (he : p % 2 = 1) :
    prediction p 0 = scale p * (47500101535 / 109987338786) ∧
    prediction p 1 = scale p * (47500101535 / 109987338786) := by
  obtain ⟨h₀,h₁⟩ := odd_windows hp he
  unfold prediction
  rw [h₀.peak_eq_of_bound (.inr (by norm_num)), h₁.peak_eq_of_bound (.inr (by norm_num))]
  exact ⟨rfl,rfl⟩

theorem predictions_even {p : ℕ} (hp : 7 ≤ p) (he : p % 2 = 0) :
    prediction p 0 = scale p * (2080 / 3423) ∧
    prediction p 1 = scale p * (80269201736 / 237404127415) := by
  obtain ⟨h₀,h₁⟩ := even_windows hp he
  unfold prediction
  rw [h₀.peak_eq_of_bound (.inr (by norm_num)), h₁.peak_eq_of_bound (.inr (by norm_num))]
  exact ⟨rfl,rfl⟩

end
end FQHEResearch.StaticD06
