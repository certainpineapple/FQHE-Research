import FQHEResearch.StaticD06Modes

/-! Exact extrema for the sum of the three matching terms.
An inactive off-diagonal pair supplies the lower endpoint in either parity. -/

namespace FQHEResearch.StaticD06
noncomputable section

variable {p ε : ℕ}

theorem slot_bound (hp : 3 ≤ p) {x : Band} (hx : Statistics p ε x)
    (t : I) (j k : ℕ) :
    localExcess p j k (x (t,j,k)) ≤ ‖x (t,j,k)‖^2 * prediction p ε := by
  by_cases hn : x (t,j,k) = 0
  · simp [hn,local_zero]
  obtain ⟨_,ha,hb⟩ := hx.support t j k hn
  have hv := mul_nonneg (sq_nonneg ‖x (t,j,k)‖) (prediction_nonneg hp ε)
  rcases lt_or_ge k p with hk|hk
  · rcases lt_or_ge j p with hj|hj
    · rw [local_value hj hk,prediction]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (scale_pos p).le
      rcases lt_trichotomy j k with h|rfl|h
      · exact (peak_spec hp ε).2 j k ⟨h.le,by omega,ha,hb,Or.inl h⟩
      · exact (peak_spec hp ε).2 j j ⟨le_rfl,by omega,ha,hb,Or.inr (hx.diagonal hn)⟩
      · rw [excess_swap p k j]
        exact (peak_spec hp ε).2 k j ⟨h.le,by omega,hb,ha,Or.inl h⟩
    · rw [local_swap,local_cutoff k hj]
      exact hv
  · rw [local_cutoff j hk]
    exact hv

theorem band_bound (hp : 3 ≤ p) {x : Band} (hx : Statistics p ε x) :
    bandEnergy p x ≤ bandMass p x * prediction p ε := by
  rw [bandEnergy,bandMass,Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => slot_bound hp hx s.1 s.2.1 s.2.2

theorem peak_mode (hp : 3 ≤ p) (ε : ℕ) :
    ∃ a b, Fits p ε a b ∧ bandEnergy p (mode p ε a b) =
      bandMass p (mode p ε a b) * prediction p ε := by
  obtain ⟨a,b,hab,he⟩ := (peak_spec hp ε).1
  refine ⟨a,b,hab.fits,mode_energy ?_⟩
  unfold Allowed at hab
  intro z
  rw [local_value (by omega : a < p) (by omega : b < p),he,prediction]

theorem zero_mode (hp : 3 ≤ p) (ε : ℕ) :
    ∃ a b, Fits p ε a b ∧ bandEnergy p (mode p ε a b) = 0 := by
  have h : Fits p ε (p-1) (p+1) := by
    constructor <;> first | omega | (unfold cutoff; omega)
  refine ⟨_,_,h,?_⟩
  have he (z : ℂ) : localExcess p (p-1) (p+1) z = ‖z‖^2 * 0 := by
    rw [local_cutoff _ (by omega : p ≤ p+1),mul_zero]
  rw [mode_energy he, mul_zero]

end
end FQHEResearch.StaticD06
