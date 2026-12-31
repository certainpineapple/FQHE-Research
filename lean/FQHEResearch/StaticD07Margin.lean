import FQHEResearch.StaticD07Envelope
import Mathlib.Data.Real.Sqrt

/-! Squaring a positive remainder makes the half-gap test entirely rational.
Here A includes the number of nontrivial subsets, B = R² and y = g τ. -/

namespace FQHEResearch.StaticD07
noncomputable section

def error (A B a y : ℝ) : ℝ :=
  A * (4*a + 2*B*(2*Real.sqrt (2*y)+y))

def remainder (A B δ a y : ℝ) : ℝ :=
  δ/2 - A*(4*a+2*B*y)

def Test (A B δ a y : ℝ) : Prop :=
  0 < remainder A B δ a y ∧ 32*A^2*B^2*y < (remainder A B δ a y)^2

variable {A B δ a y : ℝ}

theorem error_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    0 ≤ error A B a y := by unfold error; positivity

theorem error_mono {a' y' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : a ≤ a') (hy : y ≤ y') :
    error A B a y ≤ error A B a' y' := by
  apply mul_le_mul_of_nonneg_left _ hA
  apply add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hy (by norm_num))) (by norm_num)) hy

theorem test_iff (hA : 0 ≤ A) (hB : 0 ≤ B) (hy : 0 ≤ y) :
    Test A B δ a y ↔ error A B a y < δ/2 := by
  let t := 4*A*B*Real.sqrt (2*y)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t^2 = 32*A^2*B^2*y := by
    unfold t
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*y)]
    ring
  have hi : error A B a y < δ/2 ↔ t < remainder A B δ a y := by
    unfold t remainder error
    constructor <;> intro h <;> linarith
  rw [hi, Test, ← he]
  constructor
  · exact fun h => lt_of_pow_lt_pow_left₀ _ h.1.le h.2
  · exact fun h => ⟨ht.trans_lt h,pow_lt_pow_left₀ h ht (by decide)⟩

end
end FQHEResearch.StaticD07
