import FQHEResearch.ChargedB09Flat
import FQHEResearch.ChargedB09Read

/-! The contact conditions on electronic highest weights are sufficient
once the joint observations are injective and their zero-mode part has
the dimension measured independently in B.28. -/

open Module
namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal

noncomputable section

def filtered (S : Screen) := flat (68-S.spin) ⊓ LinearMap.ker (test S)

def physical (S : Screen) := flat (68-S.spin) ⊓ full

structure Calibrated (S : Screen)  : Prop extends Regular S where
  dimension : finrank ℂ (physical S) = S.d
  kills : physical S ≤ filtered S
  detects : ∀ v ∈ filtered S, inspect S v = 0 → v = 0

variable {S : Screen} {U : Submodule ℂ (P 7)}

theorem Calibrated.map_rank (h : Calibrated S) (hu : U ≤ filtered S) :
    finrank ℂ (U.map (inspect S)) = finrank ℂ U := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h.detects _ (hu (U.sub_mem a.property b.property))
  rw [map_sub]
  exact sub_eq_zero.mpr he

theorem Calibrated.kernel (h : Calibrated S) : physical S = filtered S := by
  haveI : FiniteDimensional ℂ (filtered S) := by
    unfold filtered
    infer_instance
  apply Submodule.eq_of_le_of_finrank_le h.kills
  rw [h.dimension,← h.map_rank (U:=filtered S) le_rfl]
  exact ((Submodule.finrank_le _).trans (by simp [finrank_pi_fintype]))

theorem Calibrated.image (h : Calibrated S) (hu : U ≤ flat (68-S.spin)) :
    ((full ⊓ U).map (inspect S)) =
      (U.map (report S)).comap (LinearMap.inr ℂ (Fin S.n → ℂ) (Fin S.d → ℂ)) := by
  ext y
  constructor
  · rintro ⟨v,⟨hv,hw⟩,rfl⟩
    have hz : test S v = 0 := (h.kills ⟨hu hw,hv⟩).2
    exact ⟨v,hw,Prod.ext hz rfl⟩
  · rintro ⟨v,hv,he⟩
    have hm : v ∈ filtered S := ⟨hu hv,congrArg Prod.fst he⟩
    rw [← h.kernel] at hm
    exact ⟨v,⟨hm.2,hv⟩,congrArg Prod.snd he⟩

theorem Calibrated.rank (h : Calibrated S) (hu : U ≤ flat (68-S.spin)) :
    finrank ℂ (full ⊓ U : Submodule ℂ (P 7)) = finrank ℂ
      ((U.map (report S)).comap (LinearMap.inr ℂ (Fin S.n → ℂ) (Fin S.d → ℂ))) := by
  rw [← h.image hu]
  exact (h.map_rank (U:=full ⊓ U) (fun _ hv => h.kills ⟨hu hv.2,hv.1⟩)).symm

end
end FQHEResearch.ChargedB09.Electronic
