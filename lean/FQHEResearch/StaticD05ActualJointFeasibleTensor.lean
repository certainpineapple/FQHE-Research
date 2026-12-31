import FQHEResearch.StaticD05JointActualFormAttainment
import FQHEResearch.StaticD05NormalizedLocalCharacter

/-! Genuine normalized local tensor product belongs to the concrete
joint slice sector and has exactly the required lowest product.
This discharges the nonempty hypothesis of actual joint attainment. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_tensor_slice_wave (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Index b) (w : Pattern b) (F : Wave a) (G : Wave b) :
    clusterSliceWave r v w (clusterTensorLift r F G) = coeff v (G w) • F := by
  funext u
  have hL : clusterPattern r u w ∘ clusterLeft r=u := funext (clusterPattern_left r u w)
  have hR : clusterPattern r u w ∘ clusterRight r=w := funext (clusterPattern_right r u w)
  simp only [clusterSliceWave,clusterTensorLift,hL,hR,cluster_right_slice_product,Pi.smul_apply]

@[simp] theorem flip_cluster_left (r : Fin a ⊕ Fin b ≃ Fin s) :
    clusterLeft (flipClusterEquiv r)=clusterRight r := rfl

@[simp] theorem flip_cluster_right (r : Fin a ⊕ Fin b ≃ Fin s) :
    clusterRight (flipClusterEquiv r)=clusterLeft r := rfl

theorem cluster_tensor_flip (r : Fin a ⊕ Fin b ≃ Fin s) (F : Wave a) (G : Wave b) :
    clusterTensorLift (flipClusterEquiv r) G F=clusterTensorLift r F G := by
  funext w
  simp only [clusterTensorLift,flip_cluster_left,flip_cluster_right,mul_comm]

theorem lowest_actual_local_mem {n p d : ℕ} {f : P (n+1)}
    (hrel : Relative (n+1) d f) (hphys : Physical p f) :
    lowest f∈actualLocalSpace n p d := by
  refine ⟨?_,(lowest_mem hrel).2⟩
  intro i j hne b
  have he : b∘Equiv.swap i j=(fun _=>false) ↔ b=(fun _=>false) := by
    constructor
    · intro h
      funext k
      obtain ⟨t,rfl⟩ := (Equiv.swap i j).surjective k
      exact congrFun h t
    · intro h
      rw [h]
      rfl
  unfold lowest
  rw [if_congr he rfl rfl]
  split_ifs
  · exact hphys i j hne
  · rw [map_zero,mul_zero]

def actualJointTensor (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    {F : Wave 3} {G : Wave 2}
    (hF : F∈actualLocalSpace 2 p (3*(p-1)))
    (hG : G∈actualLocalSpace 1 p (p-1)) : actualJointSpace p r := by
  have hFL : F∈Lifts (3*(p-1)) (F (fun _=>false)) := ⟨rfl,hF.2⟩
  have hGL : G∈Lifts (p-1) (G (fun _=>false)) := ⟨rfl,hG.2⟩
  have hT := cluster_tensor_lift_mem r hFL hGL
  let W : actualWaveDegreeSpace 5 (4*(p-1)) :=
    ⟨clusterTensorLift r F G,fun b=>by
      rw [show 4*(p-1)=3*(p-1)+(p-1) by omega]
      exact (hT.2 b).grade⟩
  refine ⟨W,?_⟩
  simp only [actualJointSpace,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  constructor
  · intro v w
    change clusterSliceWave r v w (clusterTensorLift r F G)∈actualLocalSpace 2 p (3*(p-1))
    rw [cluster_tensor_slice_wave]
    exact (actualLocalSpace 2 p (3*(p-1))).smul_mem _ hF
  · intro v w
    change clusterSliceWave (flipClusterEquiv r) v w (clusterTensorLift r F G)
      ∈actualLocalSpace 1 p (p-1)
    rw [← cluster_tensor_flip r F G,cluster_tensor_slice_wave]
    exact (actualLocalSpace 1 p (p-1)).smul_mem _ hG

theorem actual_joint_tensor_lowest (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    {F : Wave 3} {G : Wave 2} (hF : F∈actualLocalSpace 2 p (3*(p-1)))
    (hG : G∈actualLocalSpace 1 p (p-1)) :
    (actualJointTensor p r hF hG).val.val (fun _=>false)=
      rename (clusterLeft r) (F (fun _=>false))*
      rename (clusterRight r) (G (fun _=>false)) := rfl

def jointLocalInput (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) : P 5 :=
  rename (clusterLeft r) (normalizedTriple (p-1))*
    rename (clusterRight r) (normalizedDimer (p-1))

theorem actual_joint_fixed_nonempty (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    (actualJointFixed p r (jointLocalInput p r)).Nonempty := by
  have hF := lowest_actual_local_mem (normalized_triple_relative (p-1)) (normalized_triple_physical p)
  have hG := lowest_actual_local_mem (normalized_dimer_relative (p-1)) (normalized_dimer_physical p)
  refine ⟨actualJointTensor p r hF hG,?_⟩
  change (actualJointTensor p r hF hG).val.val (fun _=>false)=_
  rw [actual_joint_tensor_lowest]
  simp [lowest,jointLocalInput]

end
end FQHEResearch.StaticD05
