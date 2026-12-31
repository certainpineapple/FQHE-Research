import FQHEResearch.StaticD07Decay
import FQHEResearch.StaticD07Margin

/-! A single successful comparison controls every larger angular momentum. -/

namespace FQHEResearch.StaticD07
open Filter Topology
noncomputable section

def a (ρ : ℝ) (D g n : ℕ) := ((g-1:ℕ):ℝ) * eta ρ D n
def y (b : ℝ) (D L g n : ℕ) := (g:ℝ) * tau b D L n

structure Gate (ρ b A B δ : ℝ) (D L g n : ℕ) : Prop where
  size : D+L < n
  eta_lt : etaRatio ρ D n < 1
  tau_lt : tauRatio b D L n < 1
  small : a ρ D g n ≤ 1/2
  test : Test A B δ (a ρ D g n) (y b D L g n)

variable {ρ b A B δ : ℝ} {D L g n m : ℕ}

theorem a_nonneg (hρ : 0 ≤ ρ) : 0 ≤ a ρ D g n :=
  mul_nonneg (Nat.cast_nonneg _) (eta_nonneg hρ)

theorem y_nonneg (hb : 0 ≤ b) : 0 ≤ y b D L g n :=
  mul_nonneg (Nat.cast_nonneg _) (tau_nonneg hb)

theorem Gate.strict (h : Gate ρ b A B δ D L g n)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    error A B (a ρ D g n) (y b D L g n) < δ/2 :=
  (test_iff hA hB (y_nonneg hb)).mp h.test

theorem Gate.tail (h : Gate ρ b A B δ D L g n)
    (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : n ≤ m) :
    Gate ρ b A B δ D L g m := by
  have hs := h.size
  have hD : D ≤ n := by omega
  have hL : L ≤ n := by omega
  have ha : a ρ D g m ≤ a ρ D g n := mul_le_mul_of_nonneg_left
    ((eta_tail hρ hD h.eta_lt).1 m hn) (Nat.cast_nonneg _)
  have hy : y b D L g m ≤ y b D L g n := mul_le_mul_of_nonneg_left
    ((tau_tail hb hL h.tau_lt).1 m hn) (Nat.cast_nonneg _)
  exact ⟨hs.trans_le hn, (etaRatio_anti hρ hD hn).trans_lt h.eta_lt,
    (tauRatio_anti hb hL hn).trans_lt h.tau_lt, ha.trans h.small,
    (test_iff hA hB (y_nonneg hb)).mpr
      ((error_mono hA hB ha hy).trans_lt (h.strict hb hA hB))⟩

end
end FQHEResearch.StaticD07
