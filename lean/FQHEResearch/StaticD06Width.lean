import FQHEResearch.StaticD06Extrema

/-! Rayleigh widths under a uniform quadratic form error.
No bound on a minimizing high-level lift enters this estimate. -/

namespace FQHEResearch.StaticD06
noncomputable section

def width (s : Set ℝ) := sSup s - sInf s

theorem width_bounds {s : Set ℝ} {w δ : ℝ}
    (hall : ∀ t ∈ s, -δ ≤ t ∧ t ≤ w + δ)
    (hl : ∃ t ∈ s, t ≤ δ) (hu : ∃ t ∈ s, w - δ ≤ t) :
    |width s - w| ≤ 2*δ := by
  obtain ⟨a,ha,hal⟩ := hl
  obtain ⟨b,hb,hbu⟩ := hu
  have h₁ : -δ ∈ lowerBounds s := fun _ h => (hall _ h).1
  have h₂ : w + δ ∈ upperBounds s := fun _ h => (hall _ h).2
  have hinf := csInf_le (show BddBelow s from ⟨_,h₁⟩) ha
  have hsup := le_csSup (show BddAbove s from ⟨_,h₂⟩) hb
  have hlo := le_csInf (show s.Nonempty from ⟨a,ha⟩) h₁
  have hhi := csSup_le (show s.Nonempty from ⟨b,hb⟩) h₂
  unfold width
  rw [abs_le]
  constructor <;> linarith

/-- The orthogonal remainder is included in the mass but contributes
nothing to the matching operators. -/
def matchingValues (p ε : ℕ) : Set ℝ :=
  {t | ∃ x : Band, Statistics p ε x ∧ ∃ m : ℝ, 0 < m ∧ bandMass p x ≤ m ∧
    t = bandEnergy p x / m}

theorem matching_extrema {p : ℕ} (hp : 3 ≤ p) (ε : ℕ) :
    IsLeast (matchingValues p ε) 0 ∧
    IsGreatest (matchingValues p ε) (prediction p ε) := by
  obtain ⟨a,b,h,he⟩ := zero_mode hp ε
  obtain ⟨j,k,h',he'⟩ := peak_mode hp ε
  refine ⟨⟨⟨_,mode_statistics h,_,mode_pos h,le_rfl,?_⟩,?_⟩,
    ⟨⟨_,mode_statistics h',_,mode_pos h',le_rfl,?_⟩,?_⟩⟩
  · rw [he,zero_div]
  · rintro _ ⟨x,_,m,hm,_,rfl⟩
    exact div_nonneg (band_nonneg p x) hm.le
  · rw [he',mul_comm,mul_div_cancel_right₀ _ (mode_pos h').ne']
  · rintro _ ⟨x,hx,m,hm,hb,rfl⟩
    rw [div_le_iff₀ hm,mul_comm]
    exact (band_bound hp hx).trans (mul_le_mul_of_nonneg_right hb (prediction_nonneg hp ε))

theorem matching_width {p : ℕ} (hp : 3 ≤ p) (ε : ℕ) :
    width (matchingValues p ε) = prediction p ε := by
  obtain ⟨hl,hu⟩ := matching_extrema hp ε
  rw [width,hu.csSup_eq,hl.csInf_eq,sub_zero]

theorem width_estimate {p ε : ℕ} {s : Set ℝ} {δ : ℝ} (hp : 3 ≤ p)
    (hall : ∀ t ∈ s, ∃ u ∈ matchingValues p ε, |t-u| ≤ δ)
    (hm : ∀ a b, Fits p ε a b → ∃ t ∈ s,
      |t - bandEnergy p (mode p ε a b) / bandMass p (mode p ε a b)| ≤ δ) :
    |width s - prediction p ε| ≤ 2*δ := by
  obtain ⟨hl,hu⟩ := matching_extrema hp ε
  refine width_bounds ?_ ?_ ?_
  · intro t ht
    obtain ⟨u,hum,he⟩ := hall t ht
    rw [abs_le] at he
    constructor <;> linarith [hl.2 hum,hu.2 hum]
  · obtain ⟨a,b,h,he⟩ := zero_mode hp ε
    obtain ⟨t,ht,hb⟩ := hm a b h
    rw [he,zero_div,sub_zero] at hb
    exact ⟨t,ht,(le_abs_self t).trans hb⟩
  · obtain ⟨a,b,h,he⟩ := peak_mode hp ε
    obtain ⟨t,ht,hb⟩ := hm a b h
    rw [he,mul_comm,mul_div_cancel_right₀ _ (mode_pos h).ne',abs_le] at hb
    exact ⟨t,ht,by linarith⟩

end
end FQHEResearch.StaticD06
