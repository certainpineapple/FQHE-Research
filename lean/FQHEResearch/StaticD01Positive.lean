import FQHEResearch.StaticD01Penrose
import Mathlib.Tactic.Linarith

namespace FQHEResearch.StaticD01
open LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def energy (H : E →ₗ[ℂ] E) (x : E) : ℝ := (@inner ℂ _ _ x (H x)).re

structure Positive (H : E →ₗ[ℂ] E) : Prop where
  symm : H.IsSymmetric
  nonneg : ∀ x, 0 ≤ energy H x

/-- A real two-dimensional variation suffices even on the complex Hilbert space. -/
theorem Positive.energy_zero {H : E →ₗ[ℂ] E} (h : Positive H) (x : E) :
    energy H x = 0 ↔ H x = 0 := by
  refine ⟨fun hx => ?_, fun hx => by simp [energy, hx]⟩
  let a := energy H (H x) + 1
  let b := 2 * (@inner ℂ _ _ (H x) (H x)).re
  have he := h.nonneg ((a : ℂ) • x - (b : ℂ) • (H x))
  unfold energy at he hx
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, ← h.symm x (H x), Complex.conj_ofReal, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hx] at he
  change 0 ≤ (a * (a * 0 - b * _) - b * (a * _ - b * energy H (H x))) at he
  by_contra hn
  have ht : 0 < (@inner ℂ _ _ (H x) (H x)).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hn
  unfold a b at he
  nlinarith only [he, mul_pos ht ht]

variable [FiniteDimensional ℂ E]

theorem positive_gram {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (C : E →ₗ[ℂ] F) : Positive (adjoint C ∘ₗ C) := by
  constructor
  · intro x y
    rw [comp_apply, comp_apply, adjoint_inner_left, adjoint_inner_right]
  · intro x
    unfold energy
    rw [comp_apply, adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ) (x := C x)

theorem symm_range {H : E →ₗ[ℂ] E} (h : H.IsSymmetric) :
    range H = (ker H)ᗮ := by
  have hh : (range H)ᗮ = ker H := by
    ext x
    rw [Submodule.mem_orthogonal, mem_ker]
    constructor
    · intro hx
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [← h (H x) x]
      exact hx _ (mem_range_self H _)
    · rintro hx _ ⟨y, rfl⟩
      rw [h, hx, inner_zero_right]
  rw [← hh, Submodule.orthogonal_orthogonal]

end
end FQHEResearch.StaticD01
