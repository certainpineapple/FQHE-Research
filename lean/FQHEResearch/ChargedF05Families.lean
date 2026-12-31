import Mathlib.LinearAlgebra.Basis.VectorSpace
import FQHEResearch.ChargedF05Pole

/-! Polynomial dependence on the centers and the sum of marked roots.
A fixed linear operation on the polynomial in free variables preserves
this condition, including exact division by a fixed Vandermonde. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {ι E D : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
variable {A : Subalgebra ℂ (ι → ℂ)}

inductive Family (A : Subalgebra ℂ (ι → ℂ)) : (ι → E) → Prop
  | const (z : E) : Family A (fun _ => z)
  | add {f g} : Family A f → Family A g → Family A (fun t => f t + g t)
  | scale {a : ι → ℂ} {f} : a ∈ A → Family A f → Family A (fun t => a t • f t)

namespace Family

variable {f g : ι → E}

theorem lin (hf : Family A f) (L : E →ₗ[ℂ] D) : Family A (fun t => L (f t)) := by
  induction hf with
  | const z => exact const _
  | add _ _ h k => simp only [map_add]; exact h.add k
  | scale ha _ h => simp only [map_smul]; exact scale ha h

theorem sub (hf : Family A f) (hg : Family A g) : Family A (fun t => f t - g t) := by
  simpa only [LinearMap.neg_apply,LinearMap.id_apply,sub_eq_add_neg] using
    hf.add (hg.lin (-LinearMap.id : E →ₗ[ℂ] E))

theorem descend (L : E →ₗ[ℂ] D) (h : Function.Injective L)
    (hf : Family A (fun t => L (f t))) : Family A f := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr h)
  simpa only [← LinearMap.comp_apply,hr,LinearMap.id_apply] using hf.lin r

theorem mul {R : Type*} [Ring R] [Algebra ℂ R] {f g : ι → R}
    (hf : Family A f) (hg : Family A g) : Family A (fun t => f t * g t) := by
  induction hf with
  | const z => exact hg.lin (LinearMap.mul ℂ R z)
  | add _ _ h k => simp only [add_mul]; exact h.add k
  | scale ha _ h => simp only [smul_mul_assoc]; exact scale ha h

theorem pow {R : Type*} [CommRing R] [Algebra ℂ R] {f : ι → R}
    (hf : Family A f) (k : ℕ) : Family A (fun t => (f t)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem prod {R J : Type*} [CommRing R] [Algebra ℂ R] (s : Finset J)
    (g : ι → J → R) (h : ∀ i ∈ s, Family A (fun t => g t i)) :
    Family A (fun t => ∏ i ∈ s, g t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem clear {n p : ℕ} {F : ι → V n}
    (hf : Family A (fun t => base p n * F t)) : Family A F :=
  descend (LinearMap.mul ℂ (V n) (base p n)) (fun _ _ h => mul_left_cancel₀ (base_ne p n) h) hf

end Family
end FQHEResearch.OrbitalWindow.Mark
