import FQHEResearch.ChargedB06Outside
import FQHEResearch.ChargedB06Peaks
import FQHEResearch.JainA09Direction
import FQHEResearch.JainA09Internal
import FQHEResearch.JainA09Exchange

/-! Rotation stability of the original kernel. Each projector is
tested on every spectator tuple. Raising and lowering on the complement
of the six labels mix those tuples linearly. -/

namespace FQHEResearch.ChargedB06
open JainA02FluxBasis JainA02PhysicalHilbert JainA02FluxOperators JainA02FluxEigen
open JainA02UnitaryHighestSpan JainA01OriginalHamiltonian JainA01DirectionalQ
open JainA01SpectatorRaising JainA01SpectatorLadders JainA09Invariant
open JainA09Direction JainA09Internal
open SingleHole (kernel)

variable {N M p : ℕ} {J : Type} [Fintype J]

theorem stable_pair {U : Submodule ℂ (H N M)}
    (hr : Stable (transport (raiseFlux Finset.univ)) U)
    (hl : Stable (transport (lowerFlux Finset.univ)) U) : Invariant Finset.univ U := by
  refine ⟨hr,hl,fun x hx => ?_⟩
  rw [← (transport_lie _ _ _ (actual_flux_lie _)).RL]
  exact U.sub_mem (hr _ (hl x hx)) (hl _ (hr x hx))

theorem direction_global (e : Fin (N+1) ≃ Fin 6 ⊕ J) (p : ℕ) :
    Invariant Finset.univ (LinearMap.ker (directionalQ e p M)) := by
  have h := direction_invariant (M:=M) e p
  apply stable_pair <;> intro x hx <;> obtain ⟨w,rfl⟩ := (physicalEquiv N M).surjective x
  · have hr := h.raise _ hx
    rw [transport_apply] at hr
    rw [transport_apply,raiseFlux_split e,map_add]
    refine Submodule.add_mem _ hr ?_
    rw [LinearMap.mem_ker,directionalQ_zero_iff] at hx ⊢
    intro t r
    rw [spectatorExtractH_apply,spectatorExtract_outside_raise]
    simp only [map_sum,map_smul,inner_sum,inner_smul_right]
    apply Finset.sum_eq_zero
    intro a _
    rw [← spectatorExtractH_apply,hx,mul_zero]
  · have hl := h.lower _ hx
    rw [transport_apply] at hl
    rw [transport_apply,lowerFlux_split e,map_add]
    refine Submodule.add_mem _ hl ?_
    rw [LinearMap.mem_ker,directionalQ_zero_iff] at hx ⊢
    intro t r
    rw [spectatorExtractH_apply,spectatorExtract_outside_lower]
    simp only [map_sum,map_smul,inner_sum,inner_smul_right]
    apply Finset.sum_eq_zero
    intro a _
    rw [← spectatorExtractH_apply,hx,mul_zero]

theorem Q_global (S : Finset (Fin (N+1))) (p : ℕ) :
    Invariant Finset.univ (LinearMap.ker (QAt (M:=M) p S)) := by
  by_cases hs : S.card = 6
  · rw [QAt,dif_pos hs]; exact direction_global _ _
  · rw [QAt,dif_neg hs,LinearMap.ker_zero]
    constructor <;> intro _ _ <;> exact Submodule.mem_top

theorem kernel_invariant {g : ℕ → ℝ} {g6 : ℝ} (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (hg6 : 0 < g6) : Invariant Finset.univ (kernel N M p g g6) := by
  let V := JainA09Exchange.sector N p M ⊓ internal Finset.univ p
  have hi : Invariant Finset.univ V :=
    (JainA09Exchange.sector_global _ _ _).inf (internal_invariant _ _)
  have he (x : H N M) : x ∈ kernel N M p g g6 ↔
      x ∈ V ∧ ∀ S, x ∈ LinearMap.ker (QAt p S) := by
    obtain ⟨w,rfl⟩ := (physicalEquiv N M).surjective x
    simp only [kernel,JainA05Eigenspace.sector_mem,zero_smul,originalH_zero_iff _ _ _ hg hg6,
      H0_internal p g hg,V,Submodule.mem_inf,JainA09Exchange.sector_stats,LinearMap.mem_ker]
    tauto
  apply stable_pair <;> intro x hx <;> rw [he] at hx ⊢
  · exact ⟨hi.raise _ hx.1,fun S => (Q_global S p).raise _ (hx.2 S)⟩
  · exact ⟨hi.lower _ hx.1,fun S => (Q_global S p).lower _ (hx.2 S)⟩

end FQHEResearch.ChargedB06
