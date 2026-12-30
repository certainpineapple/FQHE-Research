import FQHEResearch.PairedH04Hamiltonian
import FQHEResearch.PairedH01ClosedShell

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

variable {k p : ℕ} {ι : Type} (F : ι → Module.Dual ℂ (P (N k)))
    (hp : 0 < p) (g : ℕ → ℝ) (g6 μ : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) (hμ : 0 < μ)

include hg hg6 hμ

theorem intersection (t : Parameter) :
    selectedKernel F t g g6 μ p (flux k p) =
      sphereKernel k p t g g6 ⊓ LinearMap.ker (contact F (flux k p)) := by
  ext x
  simp only [selectedKernel,sphereKernel,Submodule.mem_inf,LinearMap.mem_ker,
    sum_zero F t g g6 μ hg hg6 hμ,and_assoc]

include hp

omit hμ in
theorem in_shell (t : Parameter) (w : W k p) (hw : w ∈ kernel k p t) :
    physical k p hp w ∈ sphereKernel k p t g g6 := by
  rw [sphere_eq_map k p hp t g g6 hg hg6]
  exact ⟨w,hw,rfl⟩

theorem in_selected (t : Parameter) (w : W k p) (hw : w ∈ kernel k p t) :
    physical k p hp w ∈ selectedKernel F t g g6 μ p (flux k p) ↔
      ∀ i, F i (particleComplexEquiv (k+2) w.val) = 0 := by
  rw [intersection F g g6 μ hg hg6 hμ,Submodule.mem_inf,LinearMap.mem_ker,
    and_iff_right (in_shell hp g g6 hg hg6 t w hw),w_contact hp]

theorem selected_bound (exclude : 2 ≤ k → k % 2 = 0 →
    ∃ w : W k p, w ∈ kernel k p critical ∧
      contact F (flux k p) (physical k p hp w) ≠ 0) :
    Module.finrank ℂ (selectedKernel F critical g g6 μ p (flux k p)) ≤ 1 := by
  rw [intersection F g g6 μ hg hg6 hμ]
  let K := sphereKernel k p critical g g6
  let U := K ⊓ LinearMap.ker (contact F (flux k p))
  have hle : U ≤ K := inf_le_left
  by_cases he : coexist k critical
  · obtain ⟨_,hl,hk⟩ := he
    obtain ⟨w,hw,hn⟩ := exclude hl hk
    have hne : U ≠ K := by
      intro h
      have hm : physical k p hp w ∈ U := by
        rw [h]
        exact in_shell hp g g6 hg hg6 _ w hw
      exact hn (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hm).2)
    have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    have hd : Module.finrank ℂ K = 2 :=
      (sphere_dimension k p hp critical g g6 hg hg6).trans (dimension_two k p hp hk hl)
    rw [hd] at h
    exact Nat.le_of_lt_succ h
  · have hd : Module.finrank ℂ K = 1 :=
      (sphere_dimension k p hp critical g g6 hg hg6).trans (dimension_one k p hp critical he)
    exact (Submodule.finrank_mono hle).trans hd.le

theorem selected_line (w : W k p) (hw : w ∈ kernel k p critical)
    (hn : w ≠ 0) (hz : ∀ i, F i (particleComplexEquiv (k+2) w.val) = 0)
    (exclude : 2 ≤ k → k % 2 = 0 → ∃ y : W k p, y ∈ kernel k p critical ∧
      contact F (flux k p) (physical k p hp y) ≠ 0) :
    selectedKernel F critical g g6 μ p (flux k p) = Submodule.span ℂ {physical k p hp w} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((in_selected F hp g g6 μ hg hg6 hμ critical w hw).mpr hz)
  · have hn' : physical k p hp w ≠ 0 := fun h =>
      hn ((physical_injective k p hp) (h.trans (map_zero _).symm))
    rw [finrank_span_singleton hn']
    exact selected_bound F hp g g6 μ hg hg6 hμ exclude

end FQHEResearch.PairedH04
