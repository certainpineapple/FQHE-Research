import FQHEResearch.JainA09Invariant
import FQHEResearch.JainA01OriginalHamiltonian
import FQHEResearch.JainA05SixCutoff

/-! Paper I, §27. The actual direction projector commutes at the
level of kernels with every cluster generator, at arbitrary flux. -/

namespace FQHEResearch.JainA09Direction
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA05SixCutoff
open FQHEResearch.JainA02AngularProjector
open FQHEResearch.JainA09Invariant

variable {N M : ℕ} {J : Type*} [Fintype J]

theorem direction_invariant (e : Fin (N+1) ≃ Fin 6 ⊕ J) (p : ℕ) :
    Invariant (clusterSet e) (LinearMap.ker (directionalQ e p M)) := by
  have h0 := (peak_mem Finset.univ (sixCut p) _).mp (localDirection_mem p M).1
  have hlie := transport_lie _ _ _ (actual_flux_lie (M:=M) (N:=5) Finset.univ)
  constructor <;> intro x hx <;> obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x <;>
    rw [LinearMap.mem_ker,directionalQ_zero_iff] at hx ⊢ <;> intro v r <;>
    rw [transport_apply,spectatorExtractH_apply]
  · rw [spectatorExtract_raise,← transport_apply,transport_raise_adjoint]
    have h := hx v (r+1)
    rw [spectatorExtractH_apply,descent] at h
    exact h
  · rw [spectatorExtract_lower,← transport_apply,transport_lower_adjoint]
    cases r with
    | zero => rw [descent,h0.1,inner_zero_left]
    | succ r =>
      have h := hx v r
      rw [spectatorExtractH_apply] at h
      rw [descend_raise _ _ _ hlie _ _ h0.1 h0.2,inner_smul_left,h,mul_zero]
  · rw [spectatorExtract_z,← transport_apply,transport_z_adjoint]
    have h := hx v r
    rw [spectatorExtractH_apply] at h
    rw [descend_weight _ _ _ hlie _ _ h0.2,inner_smul_left,h,mul_zero]

theorem Q_invariant (S : Finset (Fin (N+1))) (hs : S.card = 6) (p : ℕ) :
    Invariant S (LinearMap.ker (QAt (M:=M) p S)) := by
  have h := direction_invariant (M:=M) (frameFor S hs) p
  rw [frame_clusterSet] at h
  rwa [QAt,dif_pos hs]

theorem above_Q (S : Finset (Fin (N+1))) (ho : S.Nonempty) (p : ℕ) :
    highRelativeSpan (M:=M) S (sixCut p+1) ≤ LinearMap.ker (QAt p S) := by
  obtain ⟨o,ho⟩ := ho
  intro x hx
  apply QAt_truncated S p (T:=sixCut p) le_rfl x
  rw [FQHEResearch.JainA05Cutoff.low_zero,low_orthogonal_eq_relative _ o ho,
    relative_equals_highest_sectors _ o ho]
  exact hx

end FQHEResearch.JainA09Direction
