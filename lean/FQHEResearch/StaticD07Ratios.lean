import FQHEResearch.StaticD07Envelope

/-! The two uniform ratio estimates (D.53), also valid for ρ = 0. -/

namespace FQHEResearch.StaticD07
noncomputable section

def etaRatio (ρ : ℝ) (D n : ℕ) : ℝ := ρ * growth n D
def tauRatio (b : ℝ) (D L n : ℕ) : ℝ :=
  b * growth (n+D) D * growth (n+D) L ^ 2

variable {ρ b : ℝ} {D L n m : ℕ}

theorem etaRatio_anti (hρ : 0 ≤ ρ) (hD : D ≤ n) (hn : n ≤ m) :
    etaRatio ρ D m ≤ etaRatio ρ D n :=
  mul_le_mul_of_nonneg_left (growth_anti hD hn) hρ

theorem tauRatio_anti (hb : 0 ≤ b) (hL : L ≤ n) (hn : n ≤ m) :
    tauRatio b D L m ≤ tauRatio b D L n := by
  have he := Nat.add_le_add_right hn D
  have hd : D ≤ n+D := by omega
  have hl : L ≤ n+D := by omega
  exact mul_le_mul (mul_le_mul_of_nonneg_left (growth_anti hd he) hb)
    (pow_le_pow_left₀ (growth_pos (hl.trans he)).le (growth_anti hl he) 2)
    (sq_nonneg _) (mul_nonneg hb (growth_pos hd).le)

theorem eta_step (hρ : 0 ≤ ρ) (hD : D ≤ n) :
    eta ρ D (n+1) ≤ etaRatio ρ D n * eta ρ D n := by
  rw [eta, eta, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hn := h.trans hD
  calc
    _ = ρ * growth n j * etaTerm ρ D n j := by
      rw [etaTerm, etaTerm, choose_step hn, show n+1-j = n-j+1 by omega, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (growth_le h hD) hρ) (etaTerm_nonneg hρ)

theorem tau_step (hb : 0 ≤ b) (hL : L ≤ n) :
    tau b D L (n+1) ≤ tauRatio b D L n * tau b D L n := by
  rw [tau, tau, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have h : r ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hn := h.trans hL
  have hd : D ≤ n+D := by omega
  have hl : L ≤ n+D := by omega
  calc
    _ ≤ ((n+1+D).choose D : ℝ) * ((n+1+D).choose r : ℝ)^2 / n.choose r * b^(n+1-r) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr (Nat.choose_pos hn)) (by exact_mod_cast Nat.choose_le_succ n r))
          (pow_nonneg hb _)
    _ = b * growth (n+D) D * growth (n+D) r ^ 2 * tauTerm b D n r := by
      rw [show n+1+D = n+D+1 by omega, choose_step hd, choose_step (h.trans hl),
        show n+1-r = n-r+1 by omega, pow_succ, tauTerm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (growth_pos (h.trans hl)).le (growth_le h hl) 2)
      (mul_nonneg hb (growth_pos hd).le)) (tauTerm_nonneg hb)

end
end FQHEResearch.StaticD07
