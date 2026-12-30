import FQHEResearch.StaticD03ShellIntegral

/-! Metric of homogeneous spinor orbitals. A common factor √(N+1)
is included on each leg. For the upper shell the polynomial action
is (v̄∂u − ū∂v) divided by √N, in the coordinates √N v. -/

namespace FQHEResearch.StaticD03.Sphere
open StaticD01 MeasureTheory Chart
noncomputable section

variable {N : ℕ}

theorem lower_mass (hn : 0 < N) (r : ℕ) (hr : r ≤ N) :
    normSq (false,r) (1/N) =
    ((N:ℝ)+1)*N^r * ∫ x : Axis, x.val^r * (1-x.val)^(N-r) ∂uniform := by
  change (1+1/(N:ℝ))*(1+(0:ℕ)*(1/(N:ℝ)))*radial 1 (1+0) r (1/N) = _
  rw [radial_uniform hn (by omega), show 1*N+(1+0)-(r+1) = N-r by omega, pow_succ]
  push_cast
  field_simp
  ring

theorem upper_mass (hn : 0 < N) (a b : ℕ) (hab : N = a+b) :
    normSq (true,a+1) (1/N) = ((N:ℝ)+1)*N^a *
      ∫ x : Axis, x.val^a * (1-x.val)^b * (((N:ℝ)+2)*x.val - (a+1:ℝ))^2 ∂uniform := by
  have he := excited_variance a b
  have he' : (N:ℝ) = a+b := by exact_mod_cast hab
  rw [← he'] at he
  change (1+1/(N:ℝ))*(1+(2:ℕ)*(1/(N:ℝ)))*radial 1 (1+2) (a+1) (1/N) = _
  rw [he, radial_uniform hn (by omega),
    show 1*N+(1+2)-(a+1+1) = b+1 by omega, pow_succ, pow_succ]
  unfold beta
  push_cast
  field_simp
  ring

theorem upper_edge (hn : 0 < N) :
    normSq (true,0) (1/N) = ((N:ℝ)+1)*((N:ℝ)+2)^2/N *
      ∫ x : Axis, x.val^1 * (1-x.val)^(N+1) ∂uniform := by
  change (1+1/(N:ℝ))*(1+(2:ℕ)*(1/(N:ℝ)))*radial 1 (1+2) 0 (1/N) = _
  rw [radial_uniform hn (by omega), show 1*N+(1+2)-(0+1) = N+2 by omega]
  have hb : beta 0 (N+2) = ((N:ℝ)+2)*beta 1 (N+1) := by
    rw [beta, beta, uniform_moment, uniform_moment, show 0+(N+2)+1 = 1+(N+1)+1 by omega,
      Nat.factorial_succ (N+1)]
    simp only [Nat.factorial_zero, Nat.factorial_one]
    push_cast
    ring
  unfold beta at hb
  rw [hb]
  push_cast
  field_simp
  ring

end
end FQHEResearch.StaticD03.Sphere