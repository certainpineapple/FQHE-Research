import FQHEResearch.StaticD05Four
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Fischer coefficients in the ordered tensor basis. The squared norm
of the array of d-th derivatives at zero is d! times the Bargmann norm. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

abbrev Word (d : ℕ) := Fin d → Fin 4
abbrev ArraySpace (d : ℕ) := EuclideanSpace ℂ (Word d)

def entry : ∀ d, Word d → P 4 →ₗ[ℂ] ℂ
  | 0, _ => lcoeff ℂ 0
  | d+1, w => (entry d (Fin.tail w)).comp (pderiv (w 0)).toLinearMap

def tensor (d : ℕ) : P 4 →ₗ[ℂ] ArraySpace d :=
  (WithLp.linearEquiv 2 ℂ (Word d → ℂ)).symm.toLinearMap.comp (LinearMap.pi (entry d))

theorem tensor_apply (d : ℕ) (f : P 4) (w) : tensor d f w = entry d w f := rfl

theorem tensor_norm (d : ℕ) (f : P 4) :
    ‖tensor d f‖ ^ 2 = ∑ w : Word d, ‖entry d w f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem tensor_cons (d : ℕ) (f : P 4) (i : Fin 4) (w : Word d) :
    entry (d+1) (Fin.cons i w) f = entry d w (pderiv i f) := by
  simp [entry]

theorem word_sum {R : Type*} [AddCommMonoid R] (d : ℕ) (g : Word (d+1) → R) :
    ∑ w, g w = ∑ i : Fin 4, ∑ w : Word d, g (Fin.cons i w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin 4)) g,
    Fintype.sum_prod_type]
  rfl

theorem norm_step (d : ℕ) (f : P 4) :
    ‖tensor (d+1) f‖ ^ 2 = ∑ i, ‖tensor d (pderiv i f)‖ ^ 2 := by
  rw [tensor_norm,word_sum]
  simp only [tensor_cons,tensor_norm]

theorem inner_step (d : ℕ) (f g : P 4) :
    @inner ℂ _ _ (tensor (d+1) f) (tensor (d+1) g) =
      ∑ i, @inner ℂ _ _ (tensor d (pderiv i f)) (tensor d (pderiv i g)) := by
  rw [PiLp.inner_apply,word_sum]
  simp only [PiLp.inner_apply,tensor_apply,tensor_cons]

theorem array_bound {d : ℕ} (a : Fin 4 → ℝ) (f : Fin 4 → ArraySpace d) :
    ‖∑ i, (a i : ℂ) • f i‖ ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, ‖f i‖ ^ 2 := by
  have h := norm_sum_le (Finset.univ : Finset (Fin 4)) (fun i => (a i : ℂ) • f i)
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |a i|) (fun i => ‖f i‖)

end
end FQHEResearch.StaticD05.Four
