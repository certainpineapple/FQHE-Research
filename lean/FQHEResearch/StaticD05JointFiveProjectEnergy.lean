import FQHEResearch.StaticD05JointFiveProject

/-! No energy is increased by the five actual physical projections
on the internal four edges. The proof bounds north and south
separately, required for the connected five-body cancellation. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04
noncomputable section

theorem joint_five_project_energy_le {p : ℕ} (hp : p=1 ∨ p=2)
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
    exact embedded_signed_average_right_contact_le (flipClusterEquiv r) hp (edge_ne k) F
  have hn2 : jointNorthEnergy p r G2≤jointNorthEnergy p r G1 :=
    embedded_trimer_average_energy_le hp r G1
  have hn3 : jointNorthEnergy p r G3≤jointNorthEnergy p r G2 := by
    apply Finset.sum_le_sum
    intro k hk
    exact embedded_com_right_contact_le (flipClusterEquiv r) v hv hp (edge_ne k) G2
  have hn4 : jointNorthEnergy p r G4≤jointNorthEnergy p r G3 := by
    apply Finset.sum_le_sum
    intro k hk
    exact embedded_com_left_contact_le r u hu hcu hp (edge_ne k) G3
  have hn5 : jointNorthEnergy p r G5≤jointNorthEnergy p r G4 := by
    apply Finset.sum_le_sum
    intro k hk
    exact cluster_degree_project_left_contact_le r (p-1) G4 hp (edge_ne k)
  have hn : (0:Fin 2)≠1 := by decide
  have hs1 : jointSouthEnergy p r G1≤jointSouthEnergy p r F :=
    embedded_dimer_average_energy_le hp (flipClusterEquiv r) F
  have hs2 : jointSouthEnergy p r G2≤jointSouthEnergy p r G1 :=
    embedded_signed_average_right_contact_le r hp hn G1
  have hs3 : jointSouthEnergy p r G3≤jointSouthEnergy p r G2 :=
    embedded_com_left_contact_le (flipClusterEquiv r) v hv hcv hp hn G2
  have hs4 : jointSouthEnergy p r G4≤jointSouthEnergy p r G3 :=
    embedded_com_right_contact_le r u hu hp hn G3
  have hs5 : jointSouthEnergy p r G5≤jointSouthEnergy p r G4 :=
    cluster_degree_project_right_contact_le r h4 hp hn
  exact ⟨hn5.trans (hn4.trans (hn3.trans (hn2.trans hn1))),
    hs5.trans (hs4.trans (hs3.trans (hs2.trans hs1)))⟩

end
end FQHEResearch.StaticD05
