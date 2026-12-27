import FQHEResearch.JainA10ProbeWindow
import FQHEResearch.JainA02OriginalEq13
import Mathlib.Data.Nat.Choose.Bounds

namespace FQHEResearch.JainA10Window
open JainA02OriginalEq13 JainA10Probe

/-! In the notation of the Lean development n=k+3, N k+1=2n.
The interaction order is q+1, hence the internal slice has 3*(q+1)
particles. The window is exactly (A.2), not an asymptotic replacement. -/

variable {q p k T t : ℕ}

def clearance (q p t : ℕ) :=
  t + 3*(q+1) - p*(3*(q+1)).choose 2 + 1

/-- C_{p,q+1} from (A.3), subtracting only after all positive terms
have been collected so that the natural-number formula is literal. -/
def overhead (q p : ℕ) :=
  3*(q+1)*(p+2) + 3 + (q+1)^2*(p+2) + (q+1)*(2*s₀ q p-1) - p*(q+1).choose 2

def radial (q p : ℕ) := (q+1)*(3*p+2)

structure Ready (k p T q : ℕ) : Prop where
  size : 3*(q+1) < N k+1
  slice : ∀ t, t ≤ window q p T →
    (p+1)*(3*(q+1)) + clearance q p t + 2 ≤ k+3
  fluxWindow : window q p T ≤ flux k p
  degree : T + q*radial q p ≤ flux k p
  orbit : (q+1)*radial q p + 2*T ≤ (q+1)*flux k p

theorem particles (k : ℕ) : N k + 1 = 2*(k+3) := by unfold N; omega

theorem window_add (q p T : ℕ) : window q p T = T + window q p 0 := by
  unfold window
  omega

theorem choose_bound (q p : ℕ) : p*(q+1).choose 2 ≤ (q+1)^2*(p+2) := by
  rw [mul_comm p]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (by omega)

theorem overhead_eq (q p : ℕ) :
    overhead q p + p*(q+1).choose 2 =
      3*(q+1)*(p+2) + 3 + (q+1)^2*(p+2) + (q+1)*(2*s₀ q p-1) := by
  unfold overhead
  have := choose_bound q p
  omega

theorem choose_split (q p : ℕ) :
    p*((3*(q+1)).choose 2 - (q+1).choose 2) + p*(q+1).choose 2 =
      p*(3*(q+1)).choose 2 := by
  rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.choose_le_choose _ (by omega))]

/-- Exact affine endpoint of the whole family of §11 size inequalities. -/
theorem endpoint (q p T : ℕ) :
    (p+1)*(3*(q+1)) + clearance q p (window q p T) + 2 = T + overhead q p := by
  have h := choose_bound q p
  have h' := choose_split q p
  have hh := overhead_eq q p
  have he : 3*(q+1)*(p+2) = (p+1)*(3*(q+1)) + 3*(q+1) := by ring
  unfold clearance window
  omega

theorem slice_iff (q p k T : ℕ) :
    (∀ t, t ≤ window q p T →
      (p+1)*(3*(q+1)) + clearance q p t + 2 ≤ k+3) ↔
    T + overhead q p ≤ k+3 := by
  rw [← endpoint]
  constructor
  · exact fun h => h _ le_rfl
  · intro h t ht
    unfold clearance at *
    omega

end FQHEResearch.JainA10Window
