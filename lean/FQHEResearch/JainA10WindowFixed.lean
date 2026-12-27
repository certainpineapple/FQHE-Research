import FQHEResearch.JainA10WindowReady
import Mathlib.Order.Filter.AtTopBot.Basic

namespace FQHEResearch.JainA10Window
open JainA02OriginalEq13 JainA10Probe Filter

variable {k p T : ℕ}

theorem five (p : ℕ) : overhead 4 p = 70*p+128 := by
  norm_num [overhead,s₀,Nat.choose_two_right]
  omega

/-- The last interaction order is the most demanding of the four.
This is the exact threshold for this collection of sufficient bounds,
not a claim of physical optimality. -/
theorem cost_eq (p : ℕ) : cost p = 70*p+128 := by
  have h₁ : overhead 1 p = 13*p+29 := by
    norm_num [overhead,s₀,Nat.choose_two_right]
    omega
  have h₂ : overhead 2 p = 27*p+54 := by
    norm_num [overhead,s₀,Nat.choose_two_right]
    omega
  have h₃ : overhead 3 p = 46*p+87 := by
    norm_num [overhead,s₀,Nat.choose_two_right]
    omega
  rw [cost,h₁,h₂,h₃,five]
  omega

theorem all_ready_iff (hp : 1 ≤ p) :
    (∀ q, 1 ≤ q → q ≤ 4 → Ready k p T q) ↔ T+70*p+128 ≤ k+3 := by
  constructor
  · intro h
    have he := (ready_iff hp (by decide : 1 ≤ 4) le_rfl).mp (h 4 (by decide) le_rfl)
    rw [five,← add_assoc] at he
    exact he
  · intro h
    exact all_ready hp (by rwa [cost_eq,← add_assoc])

/-- A05 fixed cutoff: an explicit finite-size threshold. -/
theorem fixed (hp : 1 ≤ p) (T : ℕ) :
    ∀ᶠ k in atTop, ∀ q, 1 ≤ q → q ≤ 4 → Ready k p T q := by
  filter_upwards [eventually_ge_atTop (T+70*p+125)] with k hk
  exact (all_ready_iff hp).mpr (by omega)

end FQHEResearch.JainA10Window
