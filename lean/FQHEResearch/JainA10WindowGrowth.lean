import FQHEResearch.JainA10WindowSize
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.Linarith

namespace FQHEResearch.JainA10Window
open JainA02OriginalEq13 JainA10Probe Filter

open scoped ENNReal

/-- Use extended nonnegative reals to avoid any precondition of
boundedness of the supplied truncation sequence. -/
def Subhalf (T : ℕ → ℕ) : Prop :=
  limsup (fun k => (T k : ℝ≥0∞) / ((N k + 1 : ℕ) : ℝ≥0∞)) atTop < 1/2

theorem ratio_margin (T : ℕ → ℕ) {b : ℝ} (hb : b < 1/2)
    (hT : ∀ᶠ k in atTop, (T k : ℝ) / ((N k+1 : ℕ) : ℝ) < b) (C : ℕ) :
    ∀ᶠ k in atTop, T k+C ≤ k+3 := by
  have hε : 0 < 1-2*b := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt ((C : ℝ)/(1-2*b))
  filter_upwards [hT,eventually_ge_atTop K] with k hk hk'
  have hC : (C : ℝ) < ((k+3:ℕ):ℝ)*(1-2*b) := by
    apply (div_lt_iff₀ hε).mp
    exact lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ k+3))
  rw [particles] at hk
  have h := (div_lt_iff₀ (by positivity : 0 < ((2*(k+3):ℕ):ℝ))).mp hk
  push_cast at h hC
  have hh : (T k : ℝ) + (C:ℝ) ≤ (k:ℝ)+3 := by linarith
  exact_mod_cast hh

theorem Subhalf.margin {T : ℕ → ℕ} (hT : Subhalf T) (C : ℕ) :
    ∀ᶠ k in atTop, T k+C ≤ k+3 := by
  unfold Subhalf at hT
  obtain ⟨b,hb,hb'⟩ := exists_between hT
  have hf : (1/2 : ℝ≥0∞) < ⊤ := ENNReal.div_lt_top (by simp) (by norm_num)
  apply ratio_margin T (b:=b.toReal) _ _ C
  · simpa using ENNReal.toReal_strict_mono hf.ne hb'
  · filter_upwards [eventually_lt_of_limsup_lt hb] with k hk
    simpa using ENNReal.toReal_strict_mono (hb'.trans hf).ne hk

theorem margin_real (T : ℕ → ℕ)
    (hT : limsup (fun k => (T k : ℝ) / ((N k+1 : ℕ) : ℝ)) atTop < 1/2)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun k => (T k : ℝ) / ((N k+1 : ℕ) : ℝ)))
    (C : ℕ) : ∀ᶠ k in atTop, T k+C ≤ k+3 := by
  obtain ⟨b,h₁,h₂⟩ := exists_between hT
  exact ratio_margin T h₂ (eventually_lt_of_limsup_lt h₁ hb) C

end FQHEResearch.JainA10Window
