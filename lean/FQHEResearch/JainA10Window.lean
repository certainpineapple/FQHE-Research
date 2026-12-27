import FQHEResearch.JainA10WindowGrowth
import FQHEResearch.JainA10WindowFixed

namespace FQHEResearch.JainA10Window
open JainA02OriginalEq13 JainA10Probe Filter

open scoped ENNReal

variable {p : ℕ} {T : ℕ → ℕ}

/-- All numerical bounds for (A.1), with no parity restriction needed
for this part of the proof. N k+1 is the number of particles. -/
theorem growing (hp : 1 ≤ p) (hT : Subhalf T) :
    ∀ᶠ k in atTop, ∀ q, 1 ≤ q → q ≤ 4 → Ready k p (T k) q := by
  filter_upwards [hT.margin (70*p+128)] with k hk
  exact (all_ready_iff hp).mpr (by omega)

theorem growing_real (hp : 1 ≤ p)
    (hT : limsup (fun k => (T k : ℝ) / ((N k+1 : ℕ) : ℝ)) atTop < 1/2)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun k => (T k : ℝ) / ((N k+1 : ℕ) : ℝ))) :
    ∀ᶠ k in atTop, ∀ q, 1 ≤ q → q ≤ 4 → Ready k p (T k) q := by
  filter_upwards [margin_real T hT hb (cost p)] with k hk
  exact all_ready hp hk

/-- Original positive even p formulation, with a cutoff sequence
indexed by the physical particle count as in the paper. -/
theorem growing_even (hp : 1 ≤ p) (_he : Even p)
    (hT : limsup (fun n => (T n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop < 1/2) :
    ∀ᶠ k in atTop, ∀ q, 1 ≤ q → q ≤ 4 → Ready k p (T (N k+1)) q := by
  obtain ⟨b,hb,hb'⟩ := exists_between hT
  have hf : (1/2 : ℝ≥0∞) < ⊤ := ENNReal.div_lt_top (by simp) (by norm_num)
  have hl : b.toReal < 1/2 := by simpa using ENNReal.toReal_strict_mono hf.ne hb'
  have ha : ∀ᶠ k in atTop, (T (N k+1) : ℝ) / ((N k+1 : ℕ) : ℝ) < b.toReal := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hb)
    filter_upwards [eventually_ge_atTop n] with k hk
    have hh := hn (N k+1) (by rw [particles]; omega)
    simpa using ENNReal.toReal_strict_mono (hb'.trans hf).ne hh
  filter_upwards [ratio_margin (fun k => T (N k+1)) hl ha (cost p)] with k hk
  exact all_ready hp hk

end FQHEResearch.JainA10Window
