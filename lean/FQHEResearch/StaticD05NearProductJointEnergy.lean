import FQHEResearch.StaticD05ProjectedLowestDistance
import FQHEResearch.StaticD05ActualJointNearMinimum

/-! All five projections preserve the true local product lowest
component. Consequently an arbitrary occupied tail near that
product projects to a genuine joint-sector lift with the same
uniform near-minimum bound. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem joint_product_reference_fixed (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (u : Axis 3) (v : Axis 2) (hu : dot u u=1) (hv : dot v v=1)
    (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j) :
    let H : Wave 5 := lowest (jointLocalInput p r)
    clusterDegreeProject r (p-1) H (fun _=>false)=H (fun _=>false) ∧
    embeddedCOMProject r u H (fun _=>false)=H (fun _=>false) ∧
    embeddedCOMProject (flipClusterEquiv r) v H (fun _=>false)=H (fun _=>false) ∧
    embeddedSignedAverage r p H (fun _=>false)=H (fun _=>false) ∧
    embeddedSignedAverage (flipClusterEquiv r) p H (fun _=>false)=H (fun _=>false) := by
  let f := normalizedTriple (p-1)
  let g := normalizedDimer (p-1)
  let H : Wave 5 := lowest (jointLocalInput p r)
  have hH : H (fun _=>false)=rename (clusterLeft r) f*rename (clusterRight r) g := by
    simp [H,lowest,jointLocalInput,f,g]
  have hH' : H (fun _=>false)=rename (clusterLeft (flipClusterEquiv r)) g*
      rename (clusterRight (flipClusterEquiv r)) f := by
    rw [hH]
    change rename (clusterLeft r) f*rename (clusterRight r) g=
      rename (clusterRight r) g*rename (clusterLeft r) f
    exact mul_comm _ _
  have hf : lower u f=0 := by
    simpa only [rename_id,AlgHom.id_apply,f] using
      relative_cluster_vacuum (normalized_triple_relative (p-1)) (id : Fin 3→Fin 3) u hcu
  have hg : lower v g=0 := by
    simpa only [rename_id,AlgHom.id_apply,g] using
      relative_cluster_vacuum (normalized_dimer_relative (p-1)) (id : Fin 2→Fin 2) v hcv
  exact ⟨cluster_degree_project_fixed_product r (normalized_dimer_relative (p-1)).grade hH,
    embedded_com_fixed_product r u hu hf g hH,
    embedded_com_fixed_product (flipClusterEquiv r) v hv hg f hH',
    embedded_average_fixed_product r p hH (normalized_triple_character p),
    embedded_average_fixed_product (flipClusterEquiv r) p hH' (normalized_dimer_character p)⟩

theorem joint_five_project_lowest_dist_le (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (u : Axis 3) (v : Axis 2) (hu : dot u u=1) (hv : dot v v=1)
    (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j) (F : Wave 5) :
    ‖jointFiveProject p r u v F (fun _=>false)-jointLocalInput p r‖ ≤
      ‖F (fun _=>false)-jointLocalInput p r‖ := by
  let H : Wave 5 := lowest (jointLocalInput p r)
  have hh : H (fun _=>false)=jointLocalInput p r := by simp [H,lowest]
  rw [← hh]
  have hf := joint_product_reference_fixed p r u v hu hv hcu hcv
  unfold jointFiveProject
  exact (cluster_degree_lowest_dist_le r _ _ H hf.1).trans
    ((embedded_com_lowest_dist_le r u hu _ H hf.2.1).trans
    ((embedded_com_lowest_dist_le (flipClusterEquiv r) v hv _ H hf.2.2.1).trans
    ((embedded_average_lowest_dist_le r p _ H hf.2.2.2.1).trans
      (embedded_average_lowest_dist_le (flipClusterEquiv r) p F H hf.2.2.2.2))))

theorem near_product_joint_energy_lower {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (u : Axis 3) (v : Axis 2)
    (hu : dot u u=1) (hv : dot v v=1) (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ F : Wave 5, Degree (4*(p-1)) F →
      ‖F (fun _=>false)-jointLocalInput p r‖<δ →
      minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r))-ε <
        jointNorthEnergy p r F+jointSouthEnergy p r F := by
  obtain ⟨δ,hδ,hnear⟩ := actual_joint_near_minimum hp r (jointLocalInput p r) hε
  refine ⟨δ,hδ,fun F hF hclose=>?_⟩
  obtain ⟨G,hG⟩ := joint_five_project_admissible p r u v hu hv hcu hcv hF
  have hdist : ‖G.val.val (fun _=>false)-jointLocalInput p r‖<δ := by
    rw [hG]
    exact lt_of_le_of_lt (joint_five_project_lowest_dist_le p r u v hu hv hcu hcv F) hclose
  have hn := hnear G hdist
  have he := joint_five_project_energy_le hp r u v hu hv hcu hcv hF
  apply lt_of_lt_of_le hn
  change jointNorthEnergy p r G.val.val+jointSouthEnergy p r G.val.val≤_
  rw [hG]
  exact add_le_add he.1 he.2

end
end FQHEResearch.StaticD05
