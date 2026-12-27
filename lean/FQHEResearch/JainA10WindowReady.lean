import FQHEResearch.JainA10WindowSize

namespace FQHEResearch.JainA10Window
open JainA02OriginalEq13 JainA10Probe

variable {k p T q : ℕ}

theorem flux_lower (hp : 1 ≤ p) (k : ℕ) : 3*(k+3) ≤ flux k p + 3 := by
  have hm := Nat.mul_le_mul_right (2*(k+3)-1) hp
  rw [one_mul] at hm
  unfold flux
  omega

/-- For the four interaction orders of (A.1), even the auxiliary
flux margins follow from the one explicit size condition in (A.3). -/
theorem margins (p q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 4) :
    3*(q+1) < 2*overhead q p ∧
    window q p 0 + 3 ≤ 3*overhead q p ∧
    q*radial q p + 3 ≤ 3*overhead q p := by
  interval_cases q <;>
    norm_num [overhead,radial,window,s₀,Nat.choose_two_right] <;> omega

theorem ready (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : q ≤ 4)
    (hk : T + overhead q p ≤ k+3) : Ready k p T q := by
  obtain ⟨hs,hf,hd⟩ := margins p q hq hq'
  have hF := flux_lower hp k
  have hb : T + q*radial q p ≤ flux k p := by omega
  refine ⟨?_,(slice_iff _ _ _ _).mpr hk,?_,hb,?_⟩
  · rw [particles]
    omega
  · rw [window_add]
    omega
  · have hh := Nat.mul_le_mul_left (q+1) hb
    have hr : radial q p ≤ q * radial q p := by
      simpa using Nat.mul_le_mul_right (radial q p) hq
    have h₁ := Nat.mul_le_mul_left (q+1) hr
    have h₂ := Nat.mul_le_mul_right T (show 2 ≤ q+1 by omega)
    rw [Nat.mul_add] at hh
    omega

theorem ready_iff (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : q ≤ 4) :
    Ready k p T q ↔ T + overhead q p ≤ k+3 :=
  ⟨fun h => (slice_iff _ _ _ _).mp h.slice,ready hp hq hq'⟩

/-- A single margin covering all steps of the descending induction. -/
def cost (p : ℕ) := max (max (overhead 1 p) (overhead 2 p)) (max (overhead 3 p) (overhead 4 p))

theorem overhead_le (p q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 4) : overhead q p ≤ cost p := by
  unfold cost
  interval_cases q <;> omega

theorem all_ready (hp : 1 ≤ p) (hk : T + cost p ≤ k+3) :
    ∀ q, 1 ≤ q → q ≤ 4 → Ready k p T q := by
  intro q hq hq'
  exact ready hp hq hq' (le_trans (Nat.add_le_add_left (overhead_le p q hq hq') T) hk)

end FQHEResearch.JainA10Window
