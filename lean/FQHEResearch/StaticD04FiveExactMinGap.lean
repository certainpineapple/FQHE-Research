import FQHEResearch.StaticD04FiveExactLocalBinding

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem joint_five_relative_minimum (l : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    minimum (jointPhysicalEnergy r (l+1))
      (jointRelativeLifts r l (3*l) l (jointLocalInput (l+1) r)) =
    minimum (jointActualEnergy (l+1) r) (actualJointFixed (l+1) r (jointLocalInput (l+1) r)) := by
  let p:=l+1
  let x:=jointLocalInput p r
  let S:=jointRelativeLifts r l (3*l) l x
  let T:=actualJointFixed p r x
  have hT : T.Nonempty := actual_joint_fixed_nonempty p r
  have hmap (F : actualJointSpace p r) (hF : F∈T) : F.val.val∈S := by
    refine ⟨hF,?_,?_⟩
    · intro v w
      simpa [p] using actual_joint_north_slice F v w
    · intro v w
      simpa [p] using actual_joint_south_slice F v w
  have hS : S.Nonempty := by
    obtain ⟨F,hF⟩:=hT
    exact ⟨F.val.val,hmap F hF⟩
  have hback (F : Wave 5) (hF : F∈S) : ∃ G∈T,G.val.val=F := by
    have hd := joint_relative_lifts_degree r hF
    have hd' : Degree (4*(p-1)) F := by simpa [p,show 3*l+l=4*l by omega] using hd
    let G : actualWaveDegreeSpace 5 (4*(p-1)) := ⟨F,hd'⟩
    have hg : G∈actualJointSpace p r := by
      simp only [actualJointSpace,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
      constructor
      · intro v w
        simpa [G,p] using hF.2.1 v w
      · intro v w
        simpa [G,p] using hF.2.2 v w
    exact ⟨⟨G,hg⟩,hF.1,rfl⟩
  have hnon (F : Wave 5) : 0≤jointPhysicalEnergy r p F := by
    rw [joint_physical_five_energy]
    exact add_nonneg (joint_north_nonneg p r F) (contact_nonneg _ _ _)
  have hn (F : actualJointSpace p r) : 0≤jointActualEnergy p r F := by
    unfold jointActualEnergy
    exact add_nonneg (joint_north_nonneg p r F.val.val) (contact_nonneg _ _ _)
  apply le_antisymm
  · apply le_minimum hT
    intro F hF
    have H:=minimum_le (fun G _=>hnon G) (hmap F hF)
    simpa only [joint_physical_five_energy,jointActualEnergy] using H
  · apply le_minimum hS
    intro F hF
    obtain ⟨G,hG,he⟩:=hback F hF
    have H:=minimum_le (fun Z _=>hn Z) hG
    simpa only [jointActualEnergy,he,joint_physical_five_energy] using H

theorem exact_five_local_minimum_gap (l : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    StaticD05.Sector.actualNorthEnergy (l+1)+StaticD03.Chart.deltaP l =
      minimum (jointActualEnergy (l+1) r) (actualJointFixed (l+1) r (jointLocalInput (l+1) r)) := by
  have H := exact_physical_five_delta l r
  change minimum (jointPhysicalEnergy r (l+1))
      (jointRelativeLifts r l (3*l) l (jointLocalInput (l+1) r)) -
      minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (normalizedTriple l)) =
      StaticD03.Chart.deltaP l at H
  rw [joint_five_relative_minimum,local_trimer_relative_minimum] at H
  unfold StaticD05.Sector.actualNorthEnergy
  simp only [Nat.add_sub_cancel] at *
  linarith

end
end FQHEResearch.StaticD05.ChartBinding
