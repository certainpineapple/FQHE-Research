import FQHEResearch.StaticD01Lift
import Mathlib.Data.Complex.BigOperators

/-! Collect finitely many channels with a common positive normalization.
Only the domain has to be finite dimensional. -/

namespace FQHEResearch.StaticD01
open LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def gram (C : E →ₗ[ℂ] F) : E →ₗ[ℂ] E :=
  adjoint C.rangeRestrict ∘ₗ C.rangeRestrict

theorem gram_inner (C : E →ₗ[ℂ] F) (x y : E) :
    @inner ℂ _ _ x (gram C y) = @inner ℂ _ _ (C x) (C y) := by
  unfold gram
  rw [comp_apply, adjoint_inner_right]
  rfl

variable {ι : Type*} [Fintype ι] (w : ℝ) (C : ι → E →ₗ[ℂ] F)

def penalty : E →ₗ[ℂ] E := (w : ℂ) • ∑ i, gram (C i)

theorem penalty_inner (x y : E) :
    @inner ℂ _ _ x (penalty w C y) =
    (w : ℂ) * ∑ i, @inner ℂ _ _ (C i x) (C i y) := by
  simp only [penalty, smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum, gram_inner]

theorem penalty_energy (x : E) :
    energy (penalty w C) x = w * ∑ i, ‖C i x‖ ^ 2 := by
  unfold energy
  rw [penalty_inner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem penalty_positive (hw : 0 ≤ w) : Positive (penalty w C) := by
  constructor
  · intro x y
    rw [← inner_conj_symm, penalty_inner, penalty_inner]
    simp only [map_mul, map_sum, Complex.conj_ofReal, inner_conj_symm]
  · intro x
    rw [penalty_energy]
    exact mul_nonneg hw (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem penalty_zero_iff (hw : 0 < w) (x : E) :
    penalty w C x = 0 ↔ ∀ i, C i x = 0 := by
  rw [← (penalty_positive w C hw.le).energy_zero, penalty_energy,
    mul_eq_zero, or_iff_right hw.ne', Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ‖C i x‖)]
  simp

theorem penalty_minimum (K : Submodule ℂ E) (hw : 0 ≤ w) (x : K) :
    IsLeast {r : ℝ | ∃ y : E, K.orthogonalProjection y = x ∧
      w * ∑ i, ‖C i y‖ ^ 2 = r} (energy (schur K (penalty w C)) x) := by
  simpa only [penalty_energy] using static_minimum K (penalty_positive w C hw) x

end
end FQHEResearch.StaticD01
