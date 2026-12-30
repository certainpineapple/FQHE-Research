import FQHEResearch.JainA09Sphere

/-! Paper I, §28. Kernels of the actual operators on the physical
exchange sector for six particles. No assumption on the flux. -/

namespace FQHEResearch.JainA09Kernels
open FQHEResearch
open JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA01OriginalHamiltonian JainA01LocalRieszDirection
open JainA09Comparison JainA09Sphere JainA09Internal JainA09Invariant
open JainA09Rule JainA09Direction JainA09SixLocal JainA09Exchange

variable {p M : ℕ}

noncomputable def rotKernel (p M : ℕ) : Submodule ℂ (H 5 M) :=
  sector 5 p M ⊓ LinearMap.ker (B6 p)

noncomputable def fullKernel (p M : ℕ) (g : ℕ → ℝ) (g6 : ℝ) : Submodule ℂ (H 5 M) :=
  sector 5 p M ⊓ LinearMap.ker (originalH p g g6)

theorem whole {S : Finset (Fin 6)} (h : S.card = 6) : S = Finset.univ :=
  Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])

theorem rot_eq (hp : 1 ≤ p) : rotKernel p M = sector 5 p M ⊓
    accepted Finset.univ (sixCut p) (sixPeak Finset.univ p) := by
  ext x
  obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
  rw [rotKernel,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker]
  apply and_congr_right
  intro hx
  rw [B6_zero hp f ((sector_stats f).mp hx)]
  exact ⟨fun h => h _ (by decide),fun h S hs => by rw [whole hs]; exact h⟩

theorem rot_invariant (hp : 1 ≤ p) : Invariant Finset.univ (rotKernel p M) := by
  rw [rot_eq hp]
  exact (sector_global _ _ _).inf (core_invariant _ _)

theorem rot_high (hp : 1 ≤ p) (ht : 2*sixCut p ≤ 6*M) :
    rotKernel p M ≤ highRelativeSpan Finset.univ (sixCut p) := by
  rw [rot_eq hp,six_rule (by decide) ht]
  exact inf_le_right.trans inf_le_left

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem full_eq : fullKernel p M g g6 = sector 5 p M ⊓
    (internal Finset.univ p ⊓ LinearMap.ker (QAt p Finset.univ)) := by
  ext x
  obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
  simp only [fullKernel,Submodule.mem_inf,LinearMap.mem_ker,originalH_zero_iff _ _ _ hg hg6,
    H0_internal p g hg]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine ⟨fun h => h _, fun h S => ?_⟩
  by_cases hs : S.card = 6
  · rw [whole hs]
    exact h
  · simp [QAt,hs]

theorem full_invariant : Invariant Finset.univ (fullKernel p M g g6) := by
  rw [full_eq g g6 hg hg6]
  exact (sector_global _ _ _).inf ((internal_invariant _ _).inf (Q_invariant _ (by decide) _))

theorem full_high (hp : 1 ≤ p) :
    fullKernel p M g g6 ≤ highRelativeSpan Finset.univ (sixCut p) := by
  rw [full_eq g g6 hg hg6]
  exact fun _ h => internal_high hp ⟨h.1,h.2.1⟩

set_option maxRecDepth 6000 in
theorem full_le_rot (hp : 1 ≤ p) (ht : 2*sixCut p ≤ 6*M) :
    fullKernel p M g g6 ≤ rotKernel p M := by
  intro x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
  rw [fullKernel,Submodule.mem_inf,LinearMap.mem_ker] at hx
  rw [rotKernel,Submodule.mem_inf,LinearMap.mem_ker]
  have hs := (sector_stats f).mp hx.1
  rw [B6_zero hp f hs]
  exact ⟨hx.1, original_passes (f:=f) g g6 hg hg6 hp ht hs hx.2⟩

end FQHEResearch.JainA09Kernels
