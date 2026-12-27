import FQHEResearch.PairedH01Basis
import FQHEResearch.PairedH01Sphere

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
open Classical

theorem shell_parameters (k p : ℕ) (hp : 0 < p) :
    N k+1 = 2*(k+3) ∧ 6 ≤ N k+1 ∧ flux k p = (2*p+1)*(k+3)-p-2 := by
  rw [count_eq]
  refine ⟨rfl, by omega, ?_⟩
  unfold flux
  rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm p 2]
  have h : p ≤ 2*p*(k+3) := by nlinarith
  omega

variable (k p : ℕ) (hp : 0 < p) (g : ℕ → ℝ) (g6 : ℝ)
  (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)

include hp hg hg6

/-- (VIII.4) for arbitrary complex t and for infinity. The theorem
also covers odd positive p with exchange character sign^(p-1). -/
theorem closed_shell_dimension (t : Parameter) :
    Module.finrank ℂ (sphereKernel k p t g g6) =
      1 + if t = some (2/3) ∧ 10 ≤ N k+1 ∧ (∃ j : ℕ, N k+1 = 4*j+2) then 1 else 0 := by
  rw [sphere_dimension k p hp t g g6 hg hg6]
  split
  · rename_i h
    obtain ⟨rfl,hl,hk⟩ := (coexist_iff k t).mpr h
    exact dimension_two k p hp hk hl
  · rename_i h
    exact dimension_one k p hp t (fun he => h ((coexist_iff k t).mp he))

theorem closed_shell_line (t : Parameter) (h : ¬ coexist k t) :
    sphereKernel k p t g g6 = Submodule.span ℂ {physical k p hp (regular k p hp t)} := by
  rw [sphere_eq_map k p hp t g g6 hg hg6, ordinary_line k p hp t h,
    Submodule.map_span, Set.image_singleton]

theorem closed_shell_infinity (hk : k % 2 = 0) :
    sphereKernel k p none g g6 = Submodule.span ℂ {physical k p hp (pairedState k p hp hk)} := by
  rw [sphere_eq_map k p hp none g g6 hg hg6, paired_infinity k p hp hk,
    Submodule.map_span, Set.image_singleton]

/-- (K.2) at coexistence. The two columns are Y(2/3) and the
electronic polynomial (VIII.5) in the physical Hilbert space. -/
theorem closed_shell_basis (hk : k % 2 = 0) (hl : 2 ≤ k) :
    let U := physical k p hp ∘ branches k p hp hk
    LinearIndependent ℂ U ∧ sphereKernel k p critical g g6 = Submodule.span ℂ (Set.range U) := by
  dsimp only
  refine ⟨(branches_independent k p hp hk hl).map' _
    (LinearMap.ker_eq_bot.mpr (physical_injective k p hp)), ?_⟩
  rw [sphere_eq_map k p hp critical g g6 hg hg6, coexistence_span k p hp hk hl,
    Submodule.map_span, Set.range_comp]

end FQHEResearch.PairedH01
