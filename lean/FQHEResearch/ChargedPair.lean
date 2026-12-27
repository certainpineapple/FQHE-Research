import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open Polynomial

/-- Paper II (4): the two-row determinant on (y-x)^2, specialized x=w.
A_i and B_i are the two polynomial coefficients of D_i=A_i+B_i ∂.
The sign agrees with Δ₂=y−x and row order (D₁,D₂). -/
noncomputable def chargedPairProjected (A₁ B₁ A₂ B₂ : ℂ[X]) (w : ℂ) : ℂ[X] :=
  (X-C w)^2*(C (A₁.eval w)*A₂-C (A₂.eval w)*A₁) +
  C 2*(X-C w)*(C (A₁.eval w)*B₂-C (A₂.eval w)*B₁ -
      C (B₁.eval w)*A₂+C (B₂.eval w)*A₁) -
  C 2*(C (B₁.eval w)*B₂-C (B₂.eval w)*B₁)

theorem chargedPairProjected_vanish (A₁ B₁ A₂ B₂ : ℂ[X]) (w : ℂ) :
    (chargedPairProjected A₁ B₁ A₂ B₂ w).eval w = 0 := by
  simp [chargedPairProjected]
  <;> ring

theorem chargedPairProjected_derivative (A₁ B₁ A₂ B₂ : ℂ[X]) (w : ℂ) :
    (chargedPairProjected A₁ B₁ A₂ B₂ w).derivative.eval w =
      4*((A₁.eval w+B₁.derivative.eval w/2)*B₂.eval w -
        (A₂.eval w+B₂.derivative.eval w/2)*B₁.eval w) := by
  simp [chargedPairProjected, pow_two, derivative_add, derivative_sub, derivative_mul]
  <;> ring

/-- Paper II (7): exact local antisymmetric coefficient, with existence
of the Vandermonde quotient established, not an assumed quotient. -/
theorem chargedPair_quotient (A₁ B₁ A₂ B₂ : ℂ[X]) (w : ℂ) :
    ∃ Q : ℂ[X], chargedPairProjected A₁ B₁ A₂ B₂ w = (X-C w)*Q ∧
      Q.eval w =
      4*((A₁.eval w+B₁.derivative.eval w/2)*B₂.eval w -
        (A₂.eval w+B₂.derivative.eval w/2)*B₁.eval w) := by
  have hd : X-C w ∣ chargedPairProjected A₁ B₁ A₂ B₂ w := by
    rw [dvd_iff_isRoot]
    exact chargedPairProjected_vanish A₁ B₁ A₂ B₂ w
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,hQ,?_⟩
  have h : (chargedPairProjected A₁ B₁ A₂ B₂ w).derivative.eval w = Q.eval w := by
    rw [hQ, derivative_mul]
    simp
  exact h.symm.trans (chargedPairProjected_derivative A₁ B₁ A₂ B₂ w)

/-- The evaluation contraction after Paper II (13). This is the
identity for coordinates in the proposed new basis, not its invertibility. -/
theorem chargedPair_fg (κ w a₁ b₁ db₁ a₂ b₂ db₂ f₁ f₂ g₁ g₂ : ℂ)
    (hf₁ : κ*f₁ = a₁+db₁/2) (hf₂ : κ*f₂ = a₂+db₂/2)
    (hg₁ : g₁=b₁+w*f₁) (hg₂ : g₂=b₂+w*f₂) :
    4*((a₁+db₁/2)*b₂-(a₂+db₂/2)*b₁) =
      4*κ*(f₁*g₂-f₂*g₁) := by
  rw [←hf₁, ←hf₂, hg₁, hg₂]
  ring

end FQHEResearch
