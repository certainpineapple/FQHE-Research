import FQHEResearch.JainA02FluxHilbert
import FQHEResearch.JainA02UnitaryHighestSpan

open scoped BigOperators
namespace FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalSU2

abbrev H (N M : ℕ) := EuclideanSpace ℂ (Config N M)

noncomputable def physicalEquiv (N M : ℕ) : FluxSpace N M≃ₗ[ℂ]H N M :=
  (weightedCoeffEquiv N M).trans (WithLp.linearEquiv 2 ℂ (Config N M→ℂ)).symm

theorem physical_inner {N M : ℕ} (f g : FluxSpace N M) :
    @inner ℂ _ _ (physicalEquiv N M f) (physicalEquiv N M g)=weightedInner f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ a,weightedCoeffEquiv N M g a*star (weightedCoeffEquiv N M f a))=_
  simpa only [mul_comm] using inner_weighted_coeff f g

noncomputable def transport {N M : ℕ} (A : FluxSpace N M→ₗ[ℂ]FluxSpace N M) : H N M→ₗ[ℂ]H N M :=
  (physicalEquiv N M).toLinearMap.comp (A.comp (physicalEquiv N M).symm.toLinearMap)

theorem transport_apply {N M : ℕ} (A : FluxSpace N M→ₗ[ℂ]FluxSpace N M) (f : FluxSpace N M) :
    transport A (physicalEquiv N M f)=physicalEquiv N M (A f) := by
  simp [transport]

theorem transport_lower_adjoint {N M : ℕ} (S : Finset (Fin (N+1))) (x y : H N M) :
    @inner ℂ _ _ x (transport (lowerFlux S) y)=@inner ℂ _ _ (transport (raiseFlux S) x) y := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  obtain ⟨g,rfl⟩ := (physicalEquiv N M).surjective y
  rw [transport_apply,transport_apply,physical_inner,physical_inner,weighted_raise_lower]

theorem transport_raise_adjoint {N M : ℕ} (S : Finset (Fin (N+1))) (x y : H N M) :
    @inner ℂ _ _ x (transport (raiseFlux S) y)=@inner ℂ _ _ (transport (lowerFlux S) x) y := by
  have h:=congrArg star (transport_lower_adjoint S y x)
  change (starRingEnd ℂ) (@inner ℂ _ _ y (transport (lowerFlux S) x)) =
    (starRingEnd ℂ) (@inner ℂ _ _ (transport (raiseFlux S) y) x) at h
  simpa only [inner_conj_symm] using h.symm

theorem transport_z_adjoint {N M : ℕ} (S : Finset (Fin (N+1))) (x y : H N M) :
    @inner ℂ _ _ x (transport (zFlux S) y)=@inner ℂ _ _ (transport (zFlux S) x) y := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  obtain ⟨g,rfl⟩ := (physicalEquiv N M).surjective y
  rw [transport_apply,transport_apply,physical_inner,physical_inner,weighted_z]

/-- Lie ladder identities are carried by the same exact physical
coefficient equivalence; this algebraic transport uses no
unitary decomposition premise. -/
theorem transport_lie {N M : ℕ} (R L Z : FluxSpace N M→ₗ[ℂ]FluxSpace N M)
    (h : LieLadder R L Z) :
    LieLadder (transport R) (transport L) (transport Z) := by
  constructor
  · intro v
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective v
    simp only [transport_apply,← map_sub,← map_smul]
    exact congrArg (physicalEquiv N M) (h.RL f)
  · intro v
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective v
    simpa only [transport_apply,map_sub,map_smul] using congrArg (physicalEquiv N M) (h.ZR f)
  · intro v
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective v
    simpa only [transport_apply,map_sub,map_smul] using congrArg (physicalEquiv N M) (h.ZL f)

end FQHEResearch.JainA02PhysicalHilbert
