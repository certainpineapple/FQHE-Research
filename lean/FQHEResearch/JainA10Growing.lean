import FQHEResearch.JainA05Inclusion
import FQHEResearch.JainA10Window

/-! Paper I, Appendix A, (A.1). The common cutoff can grow. The
quantifiers on the local matrices are inside the eventual assertion,
so the interaction at each size is arbitrary. -/

open Filter
open scoped ENNReal
namespace FQHEResearch.JainA10Growing
open JainA02OriginalEq13 JainA05Inclusion JainA10Window

variable {k p T : ℕ}

theorem finite_shell (hp : 1 ≤ p) (hsize : T+70*p+128 ≤ k+3) :
    Obstruction k p T hp :=
  obstruction hp ((all_ready_iff hp).mpr hsize)

/-- Form indexed by the closed shells, valid for either statistics. -/
theorem subhalf_shells (hp : 1 ≤ p) {cut : ℕ → ℕ} (ht : Subhalf cut) :
    ∀ᶠ k in atTop, Obstruction k p (cut k) hp := by
  filter_upwards [growing hp ht] with k hk
  exact obstruction hp hk

theorem real_shells (hp : 1 ≤ p) {cut : ℕ → ℕ}
    (ht : limsup (fun k => (cut k : ℝ) / ((N k+1 : ℕ) : ℝ)) atTop < 1/2)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun k => (cut k : ℝ) / ((N k+1 : ℕ) : ℝ))) :
    ∀ᶠ k in atTop, Obstruction k p (cut k) hp := by
  filter_upwards [growing_real hp ht hb] with k hk
  exact obstruction hp hk

/-- A10 as stated, with T indexed by the actual particle number. -/
theorem original_growing (hp : 2 ≤ p) (he : Even p) {cut : ℕ → ℕ}
    (ht : limsup (fun n => (cut n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop < 1/2) :
    ∀ᶠ k in atTop, Obstruction k p (cut (N k+1)) (by omega) := by
  filter_upwards [growing_even (by omega : 1 ≤ p) he ht] with k hk
  exact obstruction (by omega) hk

end FQHEResearch.JainA10Growing
