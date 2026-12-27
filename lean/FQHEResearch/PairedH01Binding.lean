import FQHEResearch.PairedH01Frames

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01PhysicalRiesz
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorAdjoint
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01SpectatorRaising
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01EllBinding
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02OriginalSixEmpty
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainActualPartial

theorem slice_row (k p : ℕ) (t : Parameter) (w : W k p) (f : FluxSpace (N k) (flux k p))
    (hf : f.val = particleComplexEquiv (k+2) w.val)
    (v : Block (k+3) false → Fin (flux k p+1)) :
    localRow p (flux k p) t (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f)) =
      row k p t (fun i => (v i).val) w := by
  unfold localRow
  rw [spectatorExtractH_apply, LinearEquiv.symm_apply_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← coeffW_eq_slice k p w f hf]
  unfold row measureB measureC measureA
  simp [weight]
  ring

theorem initial_iff (k p : ℕ) (t : Parameter) (w : W k p) (f : FluxSpace (N k) (flux k p))
    (hf : f.val = particleComplexEquiv (k+2) w.val) :
    (∀ v : Block (k+3) false → Fin (flux k p+1),
      localRow p (flux k p) t (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f)) = 0) ↔
    w ∈ kernel k p t := by
  rw [kernel_iff]
  constructor
  · intro hv m
    by_cases h : ∀ i, m i ≤ flux k p
    · let v : Block (k+3) false → Fin (flux k p+1) := fun i => ⟨m i, Nat.lt_succ_of_le (h i)⟩
      exact (slice_row k p t w f hf v).symm.trans (hv v)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have he := coeffW_outside_cap k p w f hf m
      simp only [row, measureB, measureC, measureA, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, he _ _ i (by omega), mul_zero, add_zero, sub_zero]
  · intro hm v
    rw [slice_row k p t w f hf v, hm]

/-- Include W in the actual flux-bounded polynomial space. -/
noncomputable def toFlux (k p : ℕ) (hp : 0 < p) :
    W k p →ₗ[ℂ] FluxSpace (N k) (flux k p) :=
  ((particleComplexEquiv (k+2)).toLinearMap.comp (W k p).subtype).codRestrict _
    (fun w => (show particleComplexEquiv (k+2) w.val ∈ Z k p from
      W_le_Zpair k p hp w.prop).fluxDegree)

noncomputable def physical (k p : ℕ) (hp : 0 < p) : W k p →ₗ[ℂ] H (N k) (flux k p) :=
  (physicalEquiv _ _).toLinearMap.comp (toFlux k p hp)

theorem physical_injective (k p : ℕ) (hp : 0 < p) : Function.Injective (physical k p hp) := by
  intro x y he
  have hf : toFlux k p hp x = toFlux k p hp y := (physicalEquiv _ _).injective he
  exact Subtype.ext ((particleComplexEquiv (k+2)).injective (congrArg Subtype.val hf))

theorem physical_iff (k p : ℕ) (hp : 0 < p) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) (w : W k p) :
    hamiltonian p t g g6 (physical k p hp w) = 0 ↔ w ∈ kernel k p t := by
  let f := toFlux k p hp w
  have hf : f.val ∈ Z k p := W_le_Zpair k p hp w.prop
  obtain ⟨hpar,h0⟩ := (physical_kernel_iff_Z k p g hg f).mp hf
  change hamiltonian p t g g6 (physicalEquiv _ _ f) = 0 ↔ _
  rw [hamiltonian_zero p t g g6 hg hg6, and_iff_right h0,
    contacts_iff_initial k p hp t g hg f hpar h0]
  exact initial_iff k p t w f rfl

end FQHEResearch.PairedH01
