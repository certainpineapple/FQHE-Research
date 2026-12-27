import FQHEResearch.StaticD01Contact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace FQHEResearch.StaticD01
open LinearMap MeasureTheory
noncomputable section

variable {n M : ℕ}

theorem norm_realization (f : SphereField n) :
    ‖realization n f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂sphere n := by
  have he : (@inner ℂ _ _ (realization n f) (realization n f)).re = ‖realization n f‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← he, sphere_inner]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal, Complex.ofReal_re]

/-- The normalized sphere integral of all squared pair jets. -/
def sphereEnergy (p : ℕ) (T : Table n M) : ℝ :=
  sphereWeight p M * ∑ l : Channel n p, ∫ t, ‖amplitude M l T t‖ ^ 2 ∂sphere n

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] Table n M)

theorem contact_energy (p : ℕ) (x : E) :
    energy (contact T p) x = sphereEnergy p (T x) := by
  simp only [contact, penalty_energy, contactMap, comp_apply, norm_realization, sphereEnergy]

theorem sphere_minimum (K : Submodule ℂ E) (p : ℕ) (hM : 0 < M) (x : K) :
    IsLeast {r : ℝ | ∃ y : E, K.orthogonalProjection y = x ∧ sphereEnergy p (T y) = r}
      (energy (schur K (contact T p)) x) := by
  simpa only [contact_energy] using static_minimum K (contact_positive T p hM) x

theorem sphere_kernel (K : Submodule ℂ E) (p : ℕ) (hM : 0 < M) (x : K) :
    schur K (contact T p) x = 0 ↔ ∃ y : E, K.orthogonalProjection y = x ∧
      ∀ (e : Pair n) (a b : ℕ), a + b < p → pairCoeff M e a b (T y) = 0 := by
  rw [← mem_ker, schur_kernel K (contact_positive T p hM)]
  constructor
  · rintro ⟨y,hy,hx⟩
    exact ⟨y,hx,(contact_zero_iff T hM y).mp hy⟩
  · rintro ⟨y,hx,hy⟩
    exact ⟨y,(contact_zero_iff T hM y).mpr hy,hx⟩

end
end FQHEResearch.StaticD01
