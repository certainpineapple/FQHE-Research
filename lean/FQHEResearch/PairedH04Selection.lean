import FQHEResearch.PairedH04Reduction
import FQHEResearch.PairedH04Responses

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02GlobalRaise

/-- Statistics-restricted kernel of H_* + μ A. -/
noncomputable def kernelA (k p : ℕ) (g : ℕ → ℝ) (g6 μ : ℝ) :=
  selectedKernel (fourTest (k:=k) (p:=p)) critical g g6 μ p (flux k p)

/-- Statistics-restricted kernel of H_* + μ B. -/
noncomputable def kernelB (k p : ℕ) (g : ℕ → ℝ) (g6 μ : ℝ) :=
  selectedKernel (fun s : Seven k p => sevenTest s (2/3)) critical g g6 μ p (flux k p)

variable (k p : ℕ) (hp : 0 < p) (g : ℕ → ℝ) (g6 μ : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) (hμ : 0 < μ)

include hp hg hg6 hμ

/-- For odd n = k+3 the positive four-body term selects the
explicit paired electronic state, including the six-electron case. -/
theorem select_paired (hk : k % 2 = 0) :
    kernelA k p g g6 μ = Submodule.span ℂ {physical k p hp (pairedState k p hp hk)} := by
  unfold kernelA
  apply selected_line _ hp g g6 μ hg hg6 hμ _ (paired_both k p hp hk).1
    (pairedState_ne k p hp hk)
  · intro v
    rw [paired_transport]
    exact four_paired hp v
  · intro hl _
    exact ⟨_,regular_mem k p hp critical,A_regular k p hp (by omega)⟩

/-- For even n the only unperturbed branch is removed by A. -/
theorem select_empty (hk : k % 2 ≠ 0) : kernelA k p g g6 μ = ⊥ := by
  rw [kernelA,intersection _ g g6 μ hg hg6 hμ,
    closed_shell_line k p hp g g6 hg hg6 critical (fun h => hk h.2.2)]
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨hm,hc⟩ := Submodule.mem_inf.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hm
  rw [LinearMap.mem_ker,map_smul,smul_eq_zero] at hc
  have ha := hc.resolve_right (A_regular k p hp (by omega))
  rw [ha,zero_smul]
  exact Submodule.zero_mem _

/-- B selects the ordinary line at every closed-shell size. -/
theorem select_regular :
    kernelB k p g g6 μ = Submodule.span ℂ {physical k p hp (regular k p hp critical)} := by
  unfold kernelB
  apply selected_line _ hp g g6 μ hg hg6 hμ _ (regular_mem k p hp critical)
    (regular_ne k p hp critical)
  · intro s
    rw [seven_test_eq s hp]
    exact seven_regular hp s (2/3)
  · intro hl hk
    exact ⟨_,(paired_both k p hp hk).1,B_paired k p hp hk hl (2/3)⟩

omit hμ in
/-- H04 at the H01 coexistence sizes, as intersections of the actual
two-dimensional physical kernel with the two local contact kernels. -/
theorem coexistence_selection (hk : k % 2 = 0) (hl : 2 ≤ k) :
    Module.finrank ℂ (sphereKernel k p critical g g6) = 2 ∧
    sphereKernel k p critical g g6 ⊓ LinearMap.ker (contactA k p) =
      Submodule.span ℂ {physical k p hp (pairedState k p hp hk)} ∧
    sphereKernel k p critical g g6 ⊓ LinearMap.ker (contactB k p (2/3)) =
      Submodule.span ℂ {physical k p hp (regular k p hp critical)} := by
  refine ⟨(sphere_dimension k p hp _ g g6 hg hg6).trans (dimension_two k p hp hk hl),?_,?_⟩
  · exact (intersection _ g g6 1 hg hg6 one_pos critical).symm.trans
      (select_paired k p hp g g6 1 hg hg6 one_pos hk)
  · exact (intersection _ g g6 1 hg hg6 one_pos critical).symm.trans
      (select_regular k p hp g g6 1 hg hg6 one_pos)

end FQHEResearch.PairedH04
