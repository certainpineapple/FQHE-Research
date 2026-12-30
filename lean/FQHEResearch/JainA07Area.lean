import FQHEResearch.JainA07Sphere

/-! Finite sums inside the sphere integral. The angular average
of any pair of coherent sections depends continuously on x. -/

open intervalIntegral
open scoped ComplexConjugate
namespace FQHEResearch.JainA07

attribute [local fun_prop] Complex.continuous_conj

structure Regular (F : ℝ → ℝ → ℂ) : Prop where
  angular : ∀ x, Continuous (F x)
  radial : Continuous (fun x => ∫ t in (0:ℝ)..1, F x t)

theorem regular_pair (n : ℕ) (f g : ℕ → ℂ) :
    Regular (fun x t => conj (sectionValue n f x t) * sectionValue n g x t) := by
  constructor
  · intro x
    unfold sectionValue angular phase
    fun_prop
  · simp only [sectionValue,angular_pair]
    unfold amplitude
    fun_prop

theorem Regular.const_mul {F : ℝ → ℝ → ℂ} (h : Regular F) (a : ℂ) :
    Regular (fun x t => a * F x t) := by
  constructor
  · exact fun x => continuous_const.mul (h.angular x)
  · simp only [integral_const_mul]
    exact continuous_const.mul h.radial

theorem sphere_const_mul (a : ℂ) (F : ℝ → ℝ → ℂ) :
    sphere (fun x t => a * F x t) = a * sphere F := by
  simp only [sphere,integral_const_mul]

variable {I : Type*} [Fintype I] (F : I → ℝ → ℝ → ℂ)

theorem sphere_sum (h : ∀ i, Regular (F i)) :
    sphere (fun x t => ∑ i, F i x t) = ∑ i, sphere (F i) := by
  have hi (x : ℝ) : (∫ t in (0:ℝ)..1, ∑ i, F i x t) =
      ∑ i, ∫ t in (0:ℝ)..1, F i x t :=
    integral_finset_sum fun i _ => ((h i).angular x).intervalIntegrable _ _
  simp only [sphere,hi]
  exact integral_finset_sum fun i _ => (h i).radial.intervalIntegrable _ _

theorem regular_sum (h : ∀ i, Regular (F i)) :
    Regular (fun x t => ∑ i, F i x t) := by
  constructor
  · intro x
    exact continuous_finset_sum _ fun i _ => (h i).angular x
  · have hi (x : ℝ) : (∫ t in (0:ℝ)..1, ∑ i, F i x t) =
        ∑ i, ∫ t in (0:ℝ)..1, F i x t :=
      integral_finset_sum fun i _ => ((h i).angular x).intervalIntegrable _ _
    simp only [hi]
    exact continuous_finset_sum _ fun i _ => (h i).radial

end FQHEResearch.JainA07