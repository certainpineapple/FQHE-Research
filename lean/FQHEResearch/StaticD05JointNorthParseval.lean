import FQHEResearch.StaticD05ActualJointFeasibleTensor
import FQHEResearch.StaticD05TrimerLiftScaledLower

/-! Exact north energy Parseval with a common finite spectator
index set for all three actual trimer contact edges. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def northRightSupport (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) : Finset (Index 2) :=
  Finset.univ.biUnion (fun k : Fin 3=>contactRightSupport r p (edge k).1 (edge k).2 F)

theorem north_right_support_subset (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (F : Wave 5) (k : Fin 3) :
    contactRightSupport r p (edge k).1 (edge k).2 F⊆northRightSupport p r F :=
  fun _ h=>Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,h⟩

theorem joint_north_parseval_on {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) (V : Finset (Index 2))
    (hV : northRightSupport p r F⊆V) :
    jointNorthEnergy p r F =
      ∑ w : Pattern 2, ∑ v ∈ V,mass v*∑ k,tripleEdge p k (clusterSliceWave r v w F) := by
  have H (k : Fin 3) := cluster_left_contact_parseval_on r hp (edge_ne k)
    F V ((north_right_support_subset p r F k).trans hV)
  unfold jointNorthEnergy
  simp only [H]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _=> ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _=> ?_
  simp only [tripleEdge,Finset.mul_sum]

theorem joint_north_slice_lowest {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5}
    {F : actualJointSpace p r} (hF : F∈actualJointFixed p r (jointLocalInput p r))
    (v : Index 2) :
    clusterSliceWave r v (fun _=>false) F.val.val (fun _=>false) =
      coeff v (normalizedDimer (p-1)) • normalizedTriple (p-1) := by
  have he : F.val.val (fun _=>false)=jointLocalInput p r := hF
  unfold clusterSliceWave
  rw [clusterPattern_false,he,jointLocalInput,cluster_right_slice_product]

theorem joint_north_slice_ground_lower {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r)) (v : Index 2) :
    ‖coeff v (normalizedDimer (p-1))‖^2 *
      trimer p (3*(p-1)) (normalizedTriple (p-1)) ≤
      ∑ k,tripleEdge p k (clusterSliceWave r v (fun _=>false) F.val.val) := by
  have hmem := actual_joint_north_slice F v (fun _=>false)
  exact trimer_lift_scaled_lower hp _
    ⟨joint_north_slice_lowest hF v,hmem.2⟩

end
end FQHEResearch.StaticD05
