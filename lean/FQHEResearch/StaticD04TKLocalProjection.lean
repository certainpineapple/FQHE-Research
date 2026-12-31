import FQHEResearch.StaticD04TKQuantitativeLocal
import FQHEResearch.StaticD05FiveTrialNormalizedLower

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem tk_lowest_degree {f : P 5} (hf : f.IsHomogeneous 4) : Degree 4 (lowest f) := by
  intro b
  by_cases hb : b=(fun _=>false)
  · subst b
    simpa [lowest,bars] using hf
  · rw [lowest,if_neg hb]
    exact isHomogeneous_zero _ _ _

theorem tk_local_reference_degree (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    (jointLocalInput 2 r).IsHomogeneous 4 := by
  obtain ⟨Y,hY⟩:=actual_joint_fixed_nonempty 2 r
  have H:=Y.val.prop (fun _=>false)
  change Y.val.val (fun _=>false)=jointLocalInput 2 r at hY
  rw [hY] at H
  simpa [bars] using H

theorem tk_project_exact_input (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) {F : Wave 5}
    (hF : Degree 4 F) (hlow : F (fun _=>false)=jointLocalInput 2 r) :
    ∃ G∈actualJointFixed 2 r (jointLocalInput 2 r),
      jointNorthEnergy 2 r G.val.val≤jointNorthEnergy 2 r F ∧
      jointSouthEnergy 2 r G.val.val≤jointSouthEnergy 2 r F := by
  let u := unitUniformAxis 3
  let v := unitUniformAxis 2
  have hu : dot u u=1 := unit_uniform_axis_unit (by decide)
  have hv : dot v v=1 := unit_uniform_axis_unit (by decide)
  obtain ⟨G,hG⟩:=joint_five_project_admissible 2 r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) hF
  have hdist:=joint_five_project_lowest_dist_le 2 r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) F
  rw [hlow,sub_self,norm_zero,← hG] at hdist
  have he : G.val.val (fun _=>false)=jointLocalInput 2 r :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)))
  have hh:=joint_five_project_all_energy_le (p:=2) r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) hF
  rw [← hG] at hh
  exact ⟨G,he,hh⟩

end
end FQHEResearch.StaticD05
