import FQHEResearch.JainA05Cutoff
import FQHEResearch.JainA01OriginalHamiltonian

/-! Paper I, §8. Verify the angular support of the specific
six-body Riesz projector from A01, including the spectator factor. -/

open scoped BigOperators
namespace FQHEResearch.JainA05SixCutoff
open FQHEResearch.JainA05Cutoff
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02AngularProjector
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01OriginalHamiltonian

variable {N M T : ℕ}

theorem peak_descent_low (S : ParticleSet N) {c : ℕ} (hc : c ≤ T)
    (x : H N M) (hx : x ∈ peakSpace S c) (r : ℕ) :
    descent (transport (lowerFlux S)) r x ∈ lowRelativeSpan S (T+1) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  obtain ⟨hR,hZ⟩ := (peak_mem S c _).mp hx
  rw [transported_descent]
  refine Submodule.subset_span ⟨f,c,r,by omega,?_,?_,rfl⟩
  · apply (physicalEquiv N M).injective
    rwa [transport_apply,← map_zero (physicalEquiv N M)] at hR
  · apply (physicalEquiv N M).injective
    rw [map_smul,← transport_apply]
    exact hZ

theorem directional_truncated {J : Type*} [Fintype J] (e : Fin (N+1) ≃ Fin 6 ⊕ J)
    (p : ℕ) (hT : 15*p+3 ≤ T) :
    Truncated (clusterSet e) T (directionalQ e p M) := by
  intro x hx
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by rw [clusterSet_card]; decide : 0 < (clusterSet e).card)
  rw [low_zero,low_orthogonal_eq_relative _ o ho,relative_equals_highest_sectors _ o ho] at hx
  rw [directionalQ_zero_iff]
  intro v r
  have hs := spectatorExtract_high e v (T+1) x hx
  have hu := high_le_low_orthogonal _ _ hs
  exact (Submodule.mem_orthogonal _ _).mp hu _ (peak_descent_low _
    (show sixCut p ≤ T from hT) (localDirection p M) (localDirection_mem p M).1 r)

theorem QAt_truncated (S : ParticleSet N) (p : ℕ) (hT : 15*p+3 ≤ T) :
    Truncated S T (QAt (M:=M) p S) := by
  unfold QAt
  split
  · rename_i hS
    have h := directional_truncated (M:=M) (frameFor S hS) p hT
    rwa [frame_clusterSet] at h
  · exact fun _ _ => rfl

theorem penalty_truncated (S : ParticleSet N) (hS : S ∈ activeClusters N)
    (p : ℕ) (hT : 15*p+3 ≤ T) :
    Truncated S T (lowProjector (M:=M) S (cutoff p S.card)) := by
  have hs : 2 ≤ S.card ∧ S.card ≤ 5 := (Finset.mem_filter.mp hS).2
  apply low_truncated
  unfold cutoff
  split_ifs <;> omega

end FQHEResearch.JainA05SixCutoff
