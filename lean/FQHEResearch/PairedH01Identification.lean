import FQHEResearch.PairedH01Sphere
import FQHEResearch.PairedH01Projective

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainCuspNormal

variable (k p : ℕ) (hp : 0 < p)

theorem physical_regular_sample (q : ℕ) :
    physical k p hp (regular k p hp (some (physicalParameter q))) =
      physical k p hp (stateVec k p q) := by
  rw [regular_sample]

theorem physical_regular_ne (t : Parameter) :
    physical k p hp (regular k p hp t) ≠ 0 := by
  intro h
  exact regular_ne k p hp t
    ((physical_injective k p hp) (h.trans (map_zero (physical k p hp)).symm))

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)

include hp hg hg6

/-- Projective tests with both coordinates free. The same formula
covers [1:0] and every nonzero multiple of any affine direction. -/
theorem physical_projective_iff (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) (w : W k p) :
    hamiltonian p (chart u v) g g6 (physical k p hp w) = 0 ↔
      ∀ m, projectiveRow k p m w u v = 0 := by
  rw [physical_iff k p hp _ g g6 hg hg6, projective_kernel k p hp w u v huv]

theorem closed_shell_singlet (t : Parameter) (f : FluxSpace (N k) (flux k p))
    (hf : physicalEquiv _ _ f ∈ sphereKernel k p t g g6) :
    raiseFlux Finset.univ f = 0 ∧ zFlux Finset.univ f = 0 ∧ lowerFlux Finset.univ f = 0 := by
  obtain ⟨hpar,hH⟩ := (sphere_iff k p t g g6 f).mp hf
  exact original_zero_modes_singlet k p hp g hg f hpar
    ((hamiltonian_zero p t g g6 hg hg6 _).mp hH).1

end FQHEResearch.PairedH01
