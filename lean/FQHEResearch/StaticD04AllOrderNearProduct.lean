import FQHEResearch.StaticD04AllOrderJointNear
import FQHEResearch.StaticD05NearProductNorthEnergy

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem near_product_all_joint_energy_lower {p : ℕ}
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (u : Axis 3) (v : Axis 2)
    (hu : dot u u=1) (hv : dot v v=1) (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ F : Wave 5, Degree (4*(p-1)) F →
      ‖F (fun _=>false)-jointLocalInput p r‖<δ →
      minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r))-ε <
        jointNorthEnergy p r F+jointSouthEnergy p r F := by
  obtain ⟨δ,hδ,hnear⟩ := actual_joint_all_near_minimum p r hε
  refine ⟨δ,hδ,fun F hF hclose=>?_⟩
  obtain ⟨G,hG⟩ := joint_five_project_admissible p r u v hu hv hcu hcv hF
  have hdist : ‖G.val.val (fun _=>false)-jointLocalInput p r‖<δ := by
    rw [hG]
    exact lt_of_le_of_lt (joint_five_project_lowest_dist_le p r u v hu hv hcu hcv F) hclose
  have hn := hnear G hdist
  have he := joint_five_project_all_energy_le r u v hu hv hcu hcv hF
  apply lt_of_lt_of_le hn
  change jointNorthEnergy p r G.val.val+jointSouthEnergy p r G.val.val≤_
  rw [hG]
  exact add_le_add he.1 he.2


theorem near_product_all_north_energy_lower {p : ℕ}
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (u : Axis 3) (v : Axis 2)
    (hu : dot u u=1) (hv : dot v v=1) (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ F : Wave 5, Degree (4*(p-1)) F →
      ‖F (fun _=>false)-jointLocalInput p r‖<δ →
      trimer p (3*(p-1)) (normalizedTriple (p-1))-ε < jointNorthEnergy p r F := by
  obtain ⟨δ,hδ,hnear⟩ := actual_joint_all_north_near p r hε
  refine ⟨δ,hδ,fun F hF hclose=>?_⟩
  obtain ⟨G,hG⟩ := joint_five_project_admissible p r u v hu hv hcu hcv hF
  have hdist : ‖G.val.val (fun _=>false)-jointLocalInput p r‖<δ := by
    rw [hG]
    exact lt_of_le_of_lt (joint_five_project_lowest_dist_le p r u v hu hv hcu hcv F) hclose
  have hn := hnear G hdist
  rw [hG] at hn
  exact hn.trans_le (joint_five_project_all_energy_le r u v hu hv hcu hcv hF).1


end
end FQHEResearch.StaticD05
