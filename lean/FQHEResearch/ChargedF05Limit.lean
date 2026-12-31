import FQHEResearch.ChargedF05Degrees
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! W.1. Inverting the finite threshold directly avoids taking a limit
through a floor function. The lower limit is extended-real valued so
there is no upper growth hypothesis on the selected body orders. -/

open Filter
namespace FQHEResearch.OrbitalWindow

variable {p b ℓ : ℕ}

/-- It is enough to test k = b + 3. -/
theorem square_bound (hp : 1 ≤ p)
    (h : ∀ k, 3 ≤ k → k ≤ ℓ → threshold p k ≤ ℓ → k ≤ b) :
    4*ℓ < (b + 3 + 2*p)^2 := by
  by_cases he : b+3 ≤ ℓ
  · have hk : ℓ < threshold p (b+3) := by
      by_contra! hl
      exact (show ¬b+3 ≤ b by omega) (h _ (by omega) he hl)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (by decide : 0 < 4))
      (threshold_bound hp (by omega))
  · nlinarith

theorem sqrt_bound (hp : 1 ≤ p)
    (h : ∀ k, 3 ≤ k → k ≤ ℓ → threshold p k ≤ ℓ → k ≤ b) :
    2 * Real.sqrt ℓ < (b : ℝ) + 3 + 2*p := by
  have hh : 4 * (ℓ : ℝ) < ((b : ℝ) + 3 + 2*p)^2 := by exact_mod_cast square_bound hp h
  have hn := Real.sq_sqrt (Nat.cast_nonneg ℓ)
  nlinarith [Real.sqrt_nonneg (ℓ : ℝ),Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) p]

theorem ratio_eventually (hp : 1 ≤ p) {order : ℕ → ℕ}
    (h : ∀ᶠ ℓ in atTop, ∀ k, 3 ≤ k → k ≤ ℓ → threshold p k ≤ ℓ → k ≤ order ℓ)
    {y : ℝ} (hy : y < 2) :
    ∀ᶠ ℓ in atTop, y < (order ℓ : ℝ) / Real.sqrt ℓ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (((3 + 2*(p : ℝ))/(2-y))^2)
  filter_upwards [h,eventually_ge_atTop n,eventually_ge_atTop 1] with ℓ hℓ h₁ h₂
  have hpos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < ℓ by omega))
  have hgt := Real.lt_sqrt_of_sq_lt (hn.trans_le (Nat.cast_le.mpr h₁))
  rw [div_lt_iff₀ (sub_pos.mpr hy)] at hgt
  rw [lt_div_iff₀ hpos]
  linarith [sqrt_bound hp hℓ]

theorem ratio_liminf (hp : 1 ≤ p) {order : ℕ → ℕ}
    (h : ∀ᶠ ℓ in atTop, ∀ k, 3 ≤ k → k ≤ ℓ → threshold p k ≤ ℓ → k ≤ order ℓ) :
    ((2 : ℝ) : EReal) ≤ liminf (fun ℓ => (((order ℓ : ℝ) / Real.sqrt ℓ : ℝ) : EReal)) atTop := by
  rw [le_liminf_iff]
  intro x hx
  obtain ⟨y,hxy,hy⟩ := EReal.exists_between_coe_real hx
  exact (ratio_eventually hp h (EReal.coe_lt_coe_iff.mp hy)).mono
    fun _ hr => hxy.trans (EReal.coe_lt_coe_iff.mpr hr)

end FQHEResearch.OrbitalWindow
