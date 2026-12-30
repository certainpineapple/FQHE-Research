import FQHEResearch.StaticD03ChartJet

/-! Gaussian moments in a fixed angular frequency. The antiholomorphic
degree of a pair is at most two, so every radial polynomial is quadratic
after removal of the common angular monomial. -/

namespace FQHEResearch.StaticD03.Chart
noncomputable section

def mu (d : ℕ) : ℝ := (Nat.factorial d : ℝ) / 2^(d+1)

theorem mu_pos (d : ℕ) : 0 < mu d := by
  have := Nat.factorial_pos d
  unfold mu
  positivity

theorem mu_succ (d : ℕ) : mu (d+1) = ((d:ℝ)+1)/2 * mu d := by
  rw [mu, mu, Nat.factorial_succ, pow_succ _ (d+1)]
  push_cast
  ring

def radialForm (d : ℕ) (x y z : ℝ) :=
  mu d * x^2 + 2*mu (d+1)*x*y + mu (d+2)*(2*x*z+y^2) +
    2*mu (d+3)*y*z + mu (d+4)*z^2

theorem radial_squares (d : ℕ) (x y z : ℝ) :
    radialForm d x y z = mu d *
      ((x+((d:ℝ)+1)/2*y+((d:ℝ)+1)*(d+2)/4*z)^2 +
       ((d:ℝ)+1)/4*(y+(d+2)*z)^2 + ((d:ℝ)+1)*(d+2)/8*z^2) := by
  unfold radialForm
  rw [mu_succ (d+3), mu_succ (d+2), mu_succ (d+1), mu_succ d]
  push_cast
  ring

theorem radial_nonneg (d : ℕ) (x y z : ℝ) : 0 ≤ radialForm d x y z := by
  rw [radial_squares]
  have := mu_pos d
  positivity

theorem radial_kernel (d : ℕ) (x y z : ℝ) :
    radialForm d x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [radial_squares, mul_eq_zero, or_iff_right (mu_pos d).ne'] at h
    have h₁ : 0 ≤ ((d:ℝ)+1)/4*(y+(d+2)*z)^2 := by positivity
    have h₂ := sq_nonneg (x+((d:ℝ)+1)/2*y+((d:ℝ)+1)*(d+2)/4*z)
    have hz : z = 0 := by
      by_contra hn
      have h₃ : 0 < ((d:ℝ)+1)*(d+2)/8*z^2 := by positivity
      linarith
    subst z
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at h
    have hy : y = 0 := by
      by_contra hn
      have h₃ : 0 < ((d:ℝ)+1)/4*y^2 := by positivity
      nlinarith [sq_nonneg (x+((d:ℝ)+1)/2*y)]
    subst y
    simpa using h
  · rintro ⟨rfl, rfl, rfl⟩
    simp [radialForm]

end
end FQHEResearch.StaticD03.Chart