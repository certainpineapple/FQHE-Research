import FQHEResearch.StaticD04ChartJointFixedLowConverse
import FQHEResearch.StaticD04AllPUniformCOM
import FQHEResearch.StaticD05EmbeddedCOMCommutation

/-! The two joint center-vacuum projections act on their own tensor
factor exactly. They preserve arbitrary correlated coefficients and
all prescribed relative inputs. Every internal contact decreases,
including arbitrary higher p. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section
variable {a b s : ℕ}

theorem embedded_com_tensor (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis a) (F : Wave a) (G : Wave b) :
    embeddedCOMProject r v (clusterTensorLift r F G) =
      clusterTensorLift r (uniformCOMProject v F) G := by
  funext w
  simp only [embeddedCOMProject,clusterTensorLift,map_mul,cluster_axis_vacuum_left,
    cluster_axis_vacuum_right,uniformCOMProject]

theorem embedded_com_tensor_right (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis b) (F : Wave a) (G : Wave b) :
    embeddedCOMProject (flipClusterEquiv r) v (clusterTensorLift r F G) =
      clusterTensorLift r F (uniformCOMProject v G) := by
  rw [← cluster_tensor_flip r F G,embedded_com_tensor,cluster_tensor_flip]

theorem embedded_com_sum {ι : Type} (T : Finset ι)
    (r : Fin a ⊕ Fin b ≃ Fin s) (v : Axis a) (F : ι → Wave s) :
    embeddedCOMProject r v (∑ i∈T,F i)=∑ i∈T,embeddedCOMProject r v (F i) := by
  funext w
  simp [embeddedCOMProject,Finset.sum_apply,map_sum]

theorem embedded_com_left_contact_le_all (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis a) (hv : dot v v=1) (hc : ∀ i j,v i=v j)
    (p : ℕ) {i j : Fin a} (hne : i≠j) (F : Wave s) :
    contact (clusterLeft r i) (clusterLeft r j) p (embeddedCOMProject r v F)≤
      contact (clusterLeft r i) (clusterLeft r j) p F := by
  have he : embeddedCOMProject r v F=occupiedWave (clusterAxis r v) 0 F := by
    funext z
    exact (axisOccupiedProject_zero _ (F z)).symm
  rw [he]
  exact occupied_internal_contact_le_all
    (fun h=>hne ((r.injective.comp Sum.inl_injective) h))
    ((cluster_axis_dot r v v).trans hv) (by
      change clusterAxis r v (clusterLeft r i)=clusterAxis r v (clusterLeft r j)
      rw [clusterAxis_left,clusterAxis_left]
      exact hc i j) p 0 F

theorem embedded_com_right_contact_le_all (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis a) (hv : dot v v=1) (p : ℕ)
    {i j : Fin b} (hne : i≠j) (F : Wave s) :
    contact (clusterRight r i) (clusterRight r j) p (embeddedCOMProject r v F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  have he : embeddedCOMProject r v F=occupiedWave (clusterAxis r v) 0 F := by
    funext z
    exact (axisOccupiedProject_zero _ (F z)).symm
  rw [he]
  exact occupied_internal_contact_le_all
    (fun h=>hne ((r.injective.comp Sum.inr_injective) h))
    ((cluster_axis_dot r v v).trans hv) (by
      change clusterAxis r v (clusterRight r i)=clusterAxis r v (clusterRight r j)
      rw [clusterAxis_right,clusterAxis_right]) p 0 F

theorem embedded_joint_com_contract {a b : ℕ} (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (v : Axis (a+1)) (hv : dot v v=1) (hc : ∀ i j,v i=v j) (p : ℕ) (F : Wave s) :
    jointPhysicalEnergy r p (embeddedCOMProject r v F)≤jointPhysicalEnergy r p F := by
  unfold jointPhysicalEnergy
  apply add_le_add
  · exact Finset.sum_le_sum fun q _=>embedded_com_left_contact_le_all r v hv hc p (ne_of_lt q.property) F
  · exact Finset.sum_le_sum fun q _=>embedded_com_right_contact_le_all r v hv p (ne_of_lt q.property) F

theorem joint_energy_flip {a b : ℕ} (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (p : ℕ) (F : Wave s) :
    jointPhysicalEnergy (flipClusterEquiv r) p F=jointPhysicalEnergy r p F := by
  unfold jointPhysicalEnergy
  simp only [flip_cluster_left,flip_cluster_right]
  rw [add_comm]

theorem both_com_contract {a b : ℕ} (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : Axis (a+1)) (v : Axis (b+1)) (hu : dot u u=1) (hv : dot v v=1)
    (hc : ∀ i j,u i=u j) (hd : ∀ i j,v i=v j) (p : ℕ) (F : Wave s) :
    jointPhysicalEnergy r p
      (embeddedCOMProject (flipClusterEquiv r) v (embeddedCOMProject r u F))≤
      jointPhysicalEnergy r p F := by
  have h := embedded_joint_com_contract (flipClusterEquiv r) v hv hd p (embeddedCOMProject r u F)
  rw [joint_energy_flip,joint_energy_flip] at h
  exact h.trans (embedded_joint_com_contract r u hu hc p F)

end
end FQHEResearch.StaticD05.ChartBinding
