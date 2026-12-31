import FQHEResearch.StaticD04D06TensorMetric
import FQHEResearch.StaticD06GramJoint

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem d06_tensor_left_contact {p d e : ℕ} (hd : d<p) (hpar : d%2=(p-1)%2)
    (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Z : StaticD06.C9) :
    contact (clusterLeft r 0) (clusterLeft r 1) p (d06TensorWave r d e Z)=
      (StaticD06.oscillatorWeight 1 d:ℝ)*(StaticD06.oscillatorWeight 1 e:ℝ)*
        StaticD06.side p d e Z := by
  classical
  let F := d06TensorWave r d e Z
  let V := allContactRightSupport r p 0 1 F ∪
    Finset.univ.biUnion (fun b : Pattern 2 => (d06PairColumn e (d06SpinIndex b) b).support)
  have hV (b : Pattern 2) : (d06PairColumn e (d06SpinIndex b) b).support⊆V :=
    fun m hm=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hm⟩)
  change contact (clusterLeft r 0) (clusterLeft r 1) p F=_
  rw [cluster_left_all_contact_parseval_on r (by decide : (0:Fin 2)≠1) F V Finset.subset_union_left]
  have H (b : Pattern 2) :
      (∑ v∈V,mass v*contact 0 1 p (clusterSliceWave r v b F)) =
      ‖d06PairColumn e (d06SpinIndex b) b‖^2 *
        contact 0 1 p (d06PairBasisWave d (fun i=>Z i (d06SpinIndex b))) := by
    simp only [F,d06_tensor_slice,all_contact_smul (by decide : (0:Fin 2)≠1)]
    have he := fischer_norm_on (d06PairColumn e (d06SpinIndex b) b) V (hV b)
    rw [he,Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _=>by ring
  simp_rw [H]
  rw [d06_spin_metric_sum e (fun k=>contact 0 1 p (d06PairBasisWave d (fun i=>Z i k)))]
  simp_rw [d06_pair_contact_eq hd hpar]
  unfold StaticD06.side
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem d06_tensor_flip (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (d e : ℕ) (Z : StaticD06.C9) :
    d06TensorWave (flipClusterEquiv r) e d (StaticD06.transpose Z)=d06TensorWave r d e Z := by
  unfold d06TensorWave
  funext b
  simp only [StaticD06.transpose,d06_pair_basis_linear,Finset.sum_apply,clusterTensorLift,
    Pi.smul_apply,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,flip_cluster_left,flip_cluster_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  simp only [smul_mul_assoc]
  congr 1
  ring

theorem d06_tensor_joint_energy {p d e : ℕ} (hd : d<p) (he : e<p)
    (hpar : d%2=(p-1)%2) (hpar' : e%2=(p-1)%2)
    (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Z : StaticD06.C9) :
    jointPhysicalEnergy r p (d06TensorWave r d e Z) =
      (StaticD06.oscillatorWeight 1 d:ℝ)*(StaticD06.oscillatorWeight 1 e:ℝ)*
        StaticD06.extend (StaticD06.jointEnergy p d e) (StaticD06.parts Z) := by
  have h1 : (Finset.univ : Finset (StaticD01.Pair 2))={⟨(0,1),by decide⟩} := by decide +kernel
  unfold jointPhysicalEnergy
  rw [h1,Finset.sum_singleton,Finset.sum_singleton,d06_tensor_left_contact hd hpar]
  have hr := d06_tensor_left_contact (e:=d) he hpar' (flipClusterEquiv r) (StaticD06.transpose Z)
  rw [d06_tensor_flip r] at hr
  simp only [flip_cluster_left] at hr
  change (StaticD06.oscillatorWeight 1 d:ℝ)*(StaticD06.oscillatorWeight 1 e:ℝ)*StaticD06.side p d e Z+
    contact (clusterRight r 0) (clusterRight r 1) p (d06TensorWave r d e Z)=_
  rw [hr,← StaticD06.parts_cost]
  ring

end
end FQHEResearch.StaticD05.ChartBinding
