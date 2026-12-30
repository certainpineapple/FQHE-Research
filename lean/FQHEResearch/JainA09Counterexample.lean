import FQHEResearch.JainA09Value

/-! Paper I, §28. A particular spin-one highest weight belongs to
the rotated kernel, but misses the three-body condition of Eq. (24). -/

open MvPolynomial
namespace FQHEResearch.JainA09Counterexample
open FQHEResearch
open JainA09Graph JainA09Color JainA09Value
open JainA02PhysicalDelta JainA02TargetClusterOrder JainA02DeltaRelativeMinimum
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA09Descendants JainA09Kernels JainA09LocalCount JainA09Exchange
open JainA09Profile JainA09Peaks JainA09Threshold JainA05LocalKernel
open JainA01HighestProjection JainA09Numbers

noncomputable def fex : FluxSpace 5 12 := ⟨examplePoly,example_flux⟩

theorem order_three :
    examplePoly ∈ relativeIdeal 0 left 3 ∧ examplePoly ∉ relativeIdeal 0 left 4 := by
  have h := Delta_pow_relative_order left 0 (by decide) (2-1)
  rw [show left.card = 3 by decide] at h
  refine ⟨Ideal.mul_mem_right _ _ h,?_⟩
  intro hf
  have hh := quotient_relative_order (p:=2) left 0 (by decide) _ S rfl hf
  rw [show left.card = 3 by decide] at hh
  have hz := vanishes (c:=1) (by decide) hh
  rw [graph_value] at hz
  norm_num at hz

theorem spin_one : physicalEquiv 5 12 fex ∈ peakSpace Finset.univ 35 := by
  rw [peak_flux,JainA06.weight_grade]
  exact ⟨Subtype.ext example_raised,example_grade⟩

theorem accepted : physicalEquiv 5 12 fex ∈ rotKernel 2 12 := by
  have hx : physicalEquiv 5 12 fex ∈ highest Finset.univ (rotKernel 2 12) 35 := by
    rw [permitted_above 12 35 (by decide) (by decide)]
    exact ⟨(sector_stats fex).mpr example_stats,spin_one⟩
  exact hx.1

theorem violates_three : examplePoly ∉ K 5 2 := by
  intro hk
  have hr := residual_of_division (Q:=S) (by decide : 1 ≤ 2) hk rfl
  have hz := vanishes (by decide : 0 < 2) (hr.cluster3 left 0 (by decide) (by decide))
  rw [graph_value] at hz
  norm_num at hz

theorem counterexample (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    physicalEquiv 5 12 fex ∈ rotKernel 2 12 ∧
    physicalEquiv 5 12 fex ∉ fullKernel 2 12 g g6 := by
  refine ⟨accepted,?_⟩
  intro hc
  have hx : physicalEquiv 5 12 fex ∈ highest Finset.univ (fullKernel 2 12 g g6) 35 :=
    ⟨hc,spin_one⟩
  rw [full_above g g6 hg hg6 (by decide),profile_peak] at hx
  exact violates_three hx.2

end FQHEResearch.JainA09Counterexample
