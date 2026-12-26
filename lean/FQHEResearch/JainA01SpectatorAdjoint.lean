import FQHEResearch.JainA01SpectatorLadders

open scoped BigOperators
namespace FQHEResearch.JainA01SpectatorAdjoint
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert

variable {N M : ℕ} {J : Type*} [Fintype J]

/-- The actual physical tensor basis and extraction are adjoints
up to precisely the spectator product norm. This identifies
literal local projector tensored with spectator identity. -/
theorem spectatorLiftH_inner (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1))
    (y : H 5 M) (x : H N M) :
    @inner ℂ _ _ (spectatorLiftH e v y) x=
      spectatorWeight v * (@inner ℂ _ _ y (spectatorExtractH e v x)) := by
  classical
  obtain ⟨f,rfl⟩:=(physicalEquiv 5 M).surjective y
  obtain ⟨g,rfl⟩:=(physicalEquiv N M).surjective x
  rw [spectatorLiftH_apply,spectatorExtractH_apply,physical_inner,physical_inner]
  unfold weightedInner
  rw [← (configProductEquiv e).sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [configProductEquiv,Equiv.coe_fn_mk,spectatorLift_coeff,inner_merge,outer_merge,
    configWeight_merge,spectatorExtract_coeff]
  rw [Finset.sum_eq_single v]
  · simp only [if_pos rfl,if_true]
    ring
  · intro v' _ hv; simp [hv]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

end FQHEResearch.JainA01SpectatorAdjoint
