import FQHEResearch.StaticD04TKLocalProjection

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

set_option maxHeartbeats 600000 in
theorem tk_local_minimum_bounds (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    let m := minimum (jointActualEnergy 2 r) (actualJointFixed 2 r (jointLocalInput 2 r))
    0≤m ∧ m≤45 ∧ 0≤Sector.actualNorthEnergy 2 ∧ Sector.actualNorthEnergy 2≤45 := by
  let L := lowest (jointLocalInput 2 r)
  let S := actualJointFixed 2 r (jointLocalInput 2 r)
  let m := minimum (jointActualEnergy 2 r) S
  change 0≤m ∧ m≤45 ∧ 0≤Sector.actualNorthEnergy 2 ∧ Sector.actualNorthEnergy 2≤45
  have hL : Degree 4 L := tk_lowest_degree (tk_local_reference_degree r)
  obtain ⟨Y,hY,hN,hS⟩:=tk_project_exact_input r hL
    (by simp [L,lowest] : L (fun _=>false)=jointLocalInput 2 r)
  have hY' : Y∈S := hY
  have hn : ‖jointLocalInput 2 r‖=1 := by
    unfold jointLocalInput
    rw [Sector.cluster_tensor_norm,normalized_triple_norm,normalized_dimer_norm,one_mul]
  have hu : jointNorthEnergy 2 r L+jointSouthEnergy 2 r L≤18 := by
    have H := tk_joint_upper r L
    change _≤18*waveFischerMass (lowest (jointLocalInput 2 r)) at H
    rw [Sector.lowest_wave_mass,hn,one_pow,mul_one] at H
    exact H
  have hp (G : actualJointSpace 2 r) (_ : G∈S) : 0≤jointActualEnergy 2 r G := by
    change 0≤jointNorthEnergy 2 r G.val.val+jointSouthEnergy 2 r G.val.val
    exact add_nonneg (joint_north_nonneg 2 r G.val.val) (contact_nonneg _ _ _)
  have hm0 : 0≤m :=
    le_minimum (q:=jointActualEnergy 2 r) ⟨Y,hY'⟩ hp
  have hmY : m≤jointActualEnergy 2 r Y :=
    minimum_le (q:=jointActualEnergy 2 r) hp hY'
  have hm18 : m≤18 := hmY.trans ((add_le_add hN hS).trans hu)
  have hnY : Sector.actualNorthEnergy 2≤jointNorthEnergy 2 r Y.val.val :=
    joint_actual_all_north_lower hY
  have hNL : Sector.actualNorthEnergy 2≤jointNorthEnergy 2 r L := hnY.trans hN
  have h0 : 0≤Sector.actualNorthEnergy 2 := by
    unfold Sector.actualNorthEnergy trimer
    apply le_minimum ⟨_,lowest_mem (normalized_triple_relative 1)⟩
    exact fun F _=>Finset.sum_nonneg fun k _=>contact_nonneg _ _ _
  have hs : 0≤jointSouthEnergy 2 r L := contact_nonneg _ _ _
  have hn18 : Sector.actualNorthEnergy 2≤18 :=
    hNL.trans ((le_add_of_nonneg_right hs).trans hu)
  exact ⟨hm0,hm18.trans (by norm_num),h0,hn18.trans (by norm_num)⟩

end
end FQHEResearch.StaticD05
