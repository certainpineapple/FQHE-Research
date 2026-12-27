import FQHEResearch.JainA05DoubleLift
import FQHEResearch.JainA05SingleLift
import FQHEResearch.JainA05Extension

/-! Paper I, §§9–10. The unrestricted two-row determinant span
equals the local clustering space on two through five particles. -/

namespace FQHEResearch.JainA05LocalEquality
open JainA05LocalRows JainA05LocalKernel JainA05DoubleLift
open JainA05SingleLift JainA05Extension

variable {p : ℕ}

theorem five_le (hp : 1 ≤ p) : K 4 p ≤ U 4 p := by
  intro f hf
  obtain ⟨Q,hQ,hz,he⟩ := remove_double hp hf
  have h := (U 4 p).add_mem he (single_lift hp Q hQ hz)
  rwa [sub_add_cancel] at h

/-- The particle count is q+1, and no degree cutoff is imposed. -/
theorem U_eq_K (q p : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (h4 : q ≤ 4) : U q p = K q p :=
  local_eq_of_five hp (five_le hp) q hq h4

end FQHEResearch.JainA05LocalEquality