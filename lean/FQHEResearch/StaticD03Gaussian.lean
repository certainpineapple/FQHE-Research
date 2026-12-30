import FQHEResearch.StaticD03Fibers
import Mathlib.Tactic.FinCases

namespace FQHEResearch.StaticD03.Chart
noncomputable section

variable {ι : Type} [Fintype ι]

def gaussianNorm (u : ι → Powers) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * gaussian (u i) (u j) * x j

def modes (u : ι → Powers) := Finset.univ.image fun i => (mode (u i)).1

theorem gaussian_sum (u : ι → Powers) (hu : ∀ i, (u i).bar ≤ 2) (x : ι → ℝ) :
    gaussianNorm u x = ∑ d ∈ modes u, radialForm d.natAbs
      (collect (mode ∘ u) x (d,0)) (collect (mode ∘ u) x (d,1))
      (collect (mode ∘ u) x (d,2)) := by
  have hf (i : ι) : mode (u i) ∈ modes u ×ˢ Finset.univ := Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, Finset.mem_univ _⟩
  rw [← gramEntry_sum, ← collapse_form (mode ∘ u) x _ hf]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [gaussian_entry (hu i) (hu j)]; rfl

theorem gaussian_nonneg (u : ι → Powers) (hu : ∀ i, (u i).bar ≤ 2) (x : ι → ℝ) :
    0 ≤ gaussianNorm u x := by
  rw [gaussian_sum u hu]
  exact Finset.sum_nonneg fun _ _ => radial_nonneg _ _ _ _

/-- The Gaussian metric has no hidden null direction after like
monomials from distinct orbital assignments are collected. -/
theorem gaussian_zero_iff (u : ι → Powers) (hu : ∀ i, (u i).bar ≤ 2) (x : ι → ℝ) :
    gaussianNorm u x = 0 ↔ ∀ d : ℤ, ∀ k : Fin 3, collect (mode ∘ u) x (d,k) = 0 := by
  rw [gaussian_sum u hu,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => radial_nonneg _ _ _ _)]
  constructor
  · intro h d k
    by_cases hd : d ∈ modes u
    · obtain ⟨h₀,h₁,h₂⟩ := (radial_kernel _ _ _ _).mp (h d hd)
      fin_cases k <;> assumption
    · apply Finset.sum_eq_zero
      intro i hi
      apply if_neg
      intro he
      exact hd (Finset.mem_image.mpr ⟨i, hi, congrArg Prod.fst he⟩)
  · exact fun h d _ => (radial_kernel _ _ _ _).mpr ⟨h d 0, h d 1, h d 2⟩

end
end FQHEResearch.StaticD03.Chart