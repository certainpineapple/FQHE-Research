import FQHEResearch.JainA07Trace
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Sum of the positive spectrum, counted with multiplicities,
from the finite-dimensional spectral theorem. -/

namespace FQHEResearch.JainA07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
  (hT : ∀ x y, @inner ℂ _ _ (T x) y = @inner ℂ _ _ x (T y))

noncomputable def energies (i : Fin (Module.finrank ℂ E)) : ℝ :=
  LinearMap.IsSymmetric.eigenvalues (T:=T) hT rfl i

noncomputable def modes : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  LinearMap.IsSymmetric.eigenvectorBasis (T:=T) hT rfl

noncomputable def positiveSpectrum : Multiset ℝ :=
  (Finset.univ.filter (fun i => 0 < energies T hT i)).val.map (energies T hT)

theorem mode_energy (i : Fin (Module.finrank ℂ E)) :
    (@inner ℂ _ _ (modes T hT i) (T (modes T hT i))).re = energies T hT i := by
  have h := (modes T hT).orthonormal.norm_eq_one i
  have hv : T (modes T hT i) = (energies T hT i:ℂ) • modes T hT i :=
    LinearMap.IsSymmetric.apply_eigenvectorBasis (T:=T) hT rfl i
  rw [hv,inner_smul_right,inner_self_eq_norm_sq_to_K,h]
  simp

theorem positive_trace (hp : ∀ x, 0 ≤ (@inner ℂ _ _ x (T x)).re) :
    (positiveSpectrum T hT).sum =
      ∑ i, (@inner ℂ _ _ (modes T hT i) (T (modes T hT i))).re := by
  change ∑ i ∈ Finset.univ.filter (fun i => 0 < energies T hT i), energies T hT i = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hn := hp (modes T hT i)
  rw [mode_energy] at hn ⊢
  split
  · rfl
  · exact le_antisymm hn (le_of_not_gt ‹¬0 < energies T hT i›)

theorem trace_to_spectrum (S : E →ₗ[ℂ] E)
    (hS : ∀ x y, @inner ℂ _ _ (S x) y = @inner ℂ _ _ x (S y))
    (hp : ∀ x, 0 ≤ (@inner ℂ _ _ x (T x)).re) (hs : ∀ x, 0 ≤ (@inner ℂ _ _ x (S x)).re)
    (hlt : ∀ B : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∑ i, (@inner ℂ _ _ (B i) (T (B i))).re < ∑ i, (@inner ℂ _ _ (B i) (S (B i))).re) :
    (positiveSpectrum T hT).sum < (positiveSpectrum S hS).sum := by
  rw [positive_trace _ _ hp,positive_trace _ _ hs,← Complex.re_sum,← Complex.re_sum,
    basis_sum S (modes S hS) (modes T hT),Complex.re_sum,Complex.re_sum]
  exact hlt _

end FQHEResearch.JainA07
