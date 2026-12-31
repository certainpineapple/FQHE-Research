import FQHEResearch.StaticD04AllOrderBidegreeContraction
import FQHEResearch.StaticD04AllOrderCOMContraction
import FQHEResearch.StaticD05JointFiveProjectEnergy

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04
noncomputable section

theorem embedded_ordered_north (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (p : ℕ) (F : Wave 5) :
    embeddedOrderedContact r p F=2*jointNorthEnergy p r F := by
  unfold embeddedOrderedContact jointNorthEnergy
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three,edge]
  have h : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  rw [swap_all_contact (fun he=> (by decide : (0:Fin 3)≠1) (h he)) p F,
    swap_all_contact (fun he=> (by decide : (0:Fin 3)≠2) (h he)) p F,
    swap_all_contact (fun he=> (by decide : (1:Fin 3)≠2) (h he)) p F]
  simp only [if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  ring

theorem embedded_ordered_dimer (r : Fin 2 ⊕ Fin 3 ≃ Fin 5) (p : ℕ) (F : Wave 5) :
    embeddedOrderedContact r p F=2*contact (clusterLeft r 0) (clusterLeft r 1) p F := by
  unfold embeddedOrderedContact
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]
  have h : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  rw [swap_all_contact (fun he=> (by decide : (0:Fin 2)≠1) (h he)) p F]
  ring

theorem embedded_all_trimer_average_energy_le {p : ℕ}
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointNorthEnergy p r (embeddedSignedAverage r p F) ≤ jointNorthEnergy p r F := by
  have H := embedded_ordered_average_le r p F
  rw [embedded_ordered_north,embedded_ordered_north] at H
  linarith

theorem embedded_all_dimer_average_energy_le {p : ℕ}
    (r : Fin 2 ⊕ Fin 3 ≃ Fin 5) (F : Wave 5) :
    contact (clusterLeft r 0) (clusterLeft r 1) p (embeddedSignedAverage r p F) ≤
      contact (clusterLeft r 0) (clusterLeft r 1) p F := by
  have H := embedded_ordered_average_le r p F
  rw [embedded_ordered_dimer,embedded_ordered_dimer] at H
  linarith

theorem joint_five_project_all_energy_le {p : ℕ}
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (u : Axis 3) (v : Axis 2)
    (hu : dot u u=1) (hv : dot v v=1) (hcu : ∀ i j,u i=u j)
    (hcv : ∀ i j,v i=v j) {F : Wave 5} (hF : Degree (4*(p-1)) F) :
    jointNorthEnergy p r (jointFiveProject p r u v F)≤jointNorthEnergy p r F ∧
    jointSouthEnergy p r (jointFiveProject p r u v F)≤jointSouthEnergy p r F := by
  let G1 := embeddedSignedAverage (flipClusterEquiv r) p F
  let G2 := embeddedSignedAverage r p G1
  let G3 := embeddedCOMProject (flipClusterEquiv r) v G2
  let G4 := embeddedCOMProject r u G3
  let G5 := clusterDegreeProject r (p-1) G4
  have h4 : Degree (3*(p-1)+(p-1)) G4 := by
    rw [show 3*(p-1)+(p-1)=4*(p-1) by omega]
    exact embedded_com_degree _ _ (embedded_com_degree _ _
      (embedded_signed_average_degree _ _ (embedded_signed_average_degree _ _ hF)))
  have hn1 : jointNorthEnergy p r G1≤jointNorthEnergy p r F := by
    apply Finset.sum_le_sum
    intro k hk
    exact embedded_signed_average_right_all_contact_le (flipClusterEquiv r) (edge_ne k) F
  have hn2 : jointNorthEnergy p r G2≤jointNorthEnergy p r G1 :=
    embedded_all_trimer_average_energy_le r G1
  have hn3 : jointNorthEnergy p r G3≤jointNorthEnergy p r G2 := by
    apply Finset.sum_le_sum
    intro k hk
    exact embedded_com_right_all_contact_le (flipClusterEquiv r) v hv (edge_ne k) G2
  have hn4 : jointNorthEnergy p r G4≤jointNorthEnergy p r G3 := by
    apply Finset.sum_le_sum
    intro k hk
    exact embedded_com_left_all_contact_le r u hu hcu (edge_ne k) G3
  have hn5 : jointNorthEnergy p r G5≤jointNorthEnergy p r G4 := by
    apply Finset.sum_le_sum
    intro k hk
    exact cluster_degree_project_left_all_contact_le r (p-1) G4 (edge_ne k)
  have hn : (0:Fin 2)≠1 := by decide
  have hs1 : jointSouthEnergy p r G1≤jointSouthEnergy p r F :=
    embedded_all_dimer_average_energy_le (flipClusterEquiv r) F
  have hs2 : jointSouthEnergy p r G2≤jointSouthEnergy p r G1 :=
    embedded_signed_average_right_all_contact_le r hn G1
  have hs3 : jointSouthEnergy p r G3≤jointSouthEnergy p r G2 :=
    embedded_com_left_all_contact_le (flipClusterEquiv r) v hv hcv hn G2
  have hs4 : jointSouthEnergy p r G4≤jointSouthEnergy p r G3 :=
    embedded_com_right_all_contact_le r u hu hn G3
  have hs5 : jointSouthEnergy p r G5≤jointSouthEnergy p r G4 :=
    cluster_degree_project_right_all_contact_le r h4 hn
  exact ⟨hn5.trans (hn4.trans (hn3.trans (hn2.trans hn1))),
    hs5.trans (hs4.trans (hs3.trans (hs2.trans hs1)))⟩

end
end FQHEResearch.StaticD05
