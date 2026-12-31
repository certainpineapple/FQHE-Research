import FQHEResearch.ChargedB09SingletRank
import FQHEResearch.ChargedB06Difference

/-! Transport the exact projected joint shell range to the actual electron
Hilbert space before invoking the existing SU(2) window theorem. -/
namespace FQHEResearch.ChargedB09
open Module Electronic Promotion ChargedB06
open JainA02PhysicalHilbert JainA02FluxOperators JainA09Invariant
open JainA02RelativeIdeal JainA02FluxBasis JainA02OriginalSinglet
open JainA02TargetClusterOrder JainA02PhysicalDelta
open Exciton (polynomial polynomial_injective)
noncomputable section

abbrev baseKernel := eight 2 (fun _ => (1:ℝ)) 1

def jointPhysical (W : Submodule ℂ (Promotion.State 7)) :
    Submodule ℂ (H 7 17) := baseKernel ⊓ W.comap (polynomial 7 17)

theorem jointPhysical_chart (W : Submodule ℂ (Promotion.State 7)) :
    (jointPhysical W).map (polynomial 7 17) = full ⊓ W := by
  have hK : baseKernel.map (polynomial 7 17) = full :=
    physical_kernel (fun _ _ _ => zero_lt_one) zero_lt_one
  ext x
  constructor
  · rintro ⟨y,⟨hy,hW⟩,rfl⟩
    have hx : polynomial 7 17 y ∈ baseKernel.map (polynomial 7 17) := ⟨y,hy,rfl⟩
    rw [hK] at hx
    exact ⟨hx,hW⟩
  · rintro ⟨hx,hW⟩
    rw [← hK] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,⟨hy,hW⟩,rfl⟩

theorem jointPhysical_invariant {I : Type*} [Fintype I] [DecidableEq I]
    (K J : I → ℕ) (hk : ∀ i, K i ≤ 14) :
    Invariant Finset.univ (jointPhysical (LinearMap.range (jointSynthesis K J))) := by
  let W := LinearMap.range (jointSynthesis K J)
  let V := W.comap (polynomial 7 17)
  have hr : JainA02UnitaryHighestSpan.Stable (Exciton.up 7 17) V := by
    intro y hy
    change polynomial 7 17 y ∈ W at hy
    change polynomial 7 17 (Exciton.up 7 17 y) ∈ W
    rw [Exciton.polynomial_up]
    obtain ⟨x,hx⟩ := hy
    exact ⟨jointUp K J x, by rw [jointSynthesis_up K J hk,hx]⟩
  have hl : JainA02UnitaryHighestSpan.Stable (Exciton.down 7 17) V := by
    intro y hy
    change polynomial 7 17 y ∈ W at hy
    change polynomial 7 17 (Exciton.down 7 17 y) ∈ W
    rw [Exciton.polynomial_down]
    obtain ⟨x,hx⟩ := hy
    exact ⟨jointDown K J x, by rw [jointSynthesis_down K J hk,hx]⟩
  have hz : JainA02UnitaryHighestSpan.Stable (Exciton.twiceZ 7 17) V := by
    intro y hy
    rw [← (Exciton.lie 7 17).RL]
    exact V.sub_mem (hr _ (hl _ hy)) (hl _ (hr _ hy))
  have hbase : Invariant Finset.univ (baseKernel : Submodule ℂ (H 7 17)) :=
    kernel_invariant (N:=7) (M:=17) (p:=2) (g:=fun _=>1) (g6:=1)
      (fun _ _ _=>zero_lt_one) zero_lt_one
  have hV : Invariant Finset.univ V := ⟨hr,hl,hz⟩
  exact hbase.inf hV

theorem shellPhysical_invariant (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 14) :
    Invariant Finset.univ (jointPhysical (shellCut 1 d)) := by
  rw [shellCut_one_eq_jointRange d hd hD]
  exact jointPhysical_invariant oneK oneH (fun i => by
    change i.val.1.val ≤ 14
    omega)

theorem jointPhysical_ambient (W : Submodule ℂ (Promotion.State 7)) :
    jointPhysical W ≤ ambient := by
  intro y hy
  obtain ⟨w,rfl⟩ := (physicalEquiv 7 17).surjective y
  rw [ambient,JainA05Eigenspace.sector_mem]
  exact ⟨by simp,(JainA05Eigenspace.sector_mem _ _ _ _ |>.mp hy.1).2⟩

def jointPeak (W : Submodule ℂ (Promotion.State 7)) (l : ℕ) :=
    full ⊓ (flat (68-l) ⊓ W)

theorem jointPeak_rank (W : Submodule ℂ (Promotion.State 7)) (l : ℕ) :
    finrank ℂ (peaks (jointPhysical W) (68-l)) = finrank ℂ (jointPeak W l) := by
  rw [(Submodule.equivMapOfInjective _ (polynomial_injective 7 17) _).finrank_eq,
    peak_chart _ (jointPhysical_ambient W),jointPhysical_chart]
  have he : flat (68-l) ⊓ (full ⊓ W) = jointPeak W l := by
    unfold jointPeak
    rw [inf_left_comm]
  exact congrArg (fun U : Submodule ℂ (Promotion.State 7)=>finrank ℂ U) he

theorem jointPhysical_window (W : Submodule ℂ (Promotion.State 7))
    (hW : Invariant Finset.univ (jointPhysical W)) :
    finrank ℂ (full ⊓ W : Submodule ℂ (Promotion.State 7)) =
      9*finrank ℂ (jointPeak W 4) + 7*finrank ℂ (jointPeak W 3) +
      5*finrank ℂ (jointPeak W 2) + 3*finrank ℂ (jointPeak W 1) +
      finrank ℂ (jointPeak W 0) := by
  have hz : ∀ d < 64, peaks (jointPhysical W) d = ⊥ := by
    intro d hd
    have hmin : ChargedB06.shift 7 2 + ChargedB06.lower 8=64 := by decide
    have hp : peaks (baseKernel : Submodule ℂ (H 7 17)) d = ⊥ :=
      peak_zero (N:=7) (M:=17) (p:=2) (g:=fun _ => 1)
        (g6:=1) (fun _ _ _ => zero_lt_one) zero_lt_one (by decide) (by decide)
        (d:=d) (by rw [hmin];exact hd)
    apply eq_bot_iff.mpr
    rw [← hp]
    have hle : jointPhysical W ≤ (baseKernel : Submodule ℂ (H 7 17)) :=
      fun x hx=>hx.1
    exact inf_le_inf_right _ hle
  rw [← jointPhysical_chart W,
    ← (Submodule.equivMapOfInjective _ (polynomial_injective 7 17) _).finrank_eq,
    window _ hW 64 4 (by decide) hz]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change 9*finrank ℂ (peaks (jointPhysical W) (68-4)) +
    7*finrank ℂ (peaks (jointPhysical W) (68-3)) +
    5*finrank ℂ (peaks (jointPhysical W) (68-2)) +
    3*finrank ℂ (peaks (jointPhysical W) (68-1)) +
    1*finrank ℂ (peaks (jointPhysical W) (68-0)) = _
  simp only [jointPeak_rank,one_mul]

end
end FQHEResearch.ChargedB09
