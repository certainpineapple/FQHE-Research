import FQHEResearch.StaticD05ReverseClusterLocalSector
import FQHEResearch.StaticD05ActualWaveDegreeFinite

/-! Actual local relative and exchange subspaces of oscillator
waves. The joint sector consists of common waves whose genuine
left and right spectator slices belong to these local subspaces.
No arbitrary Groups certificates or tensor basis are postulated. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def actualLocalSpace (n p d : ℕ) : Submodule ℂ (Wave (n+1)) where
  carrier := {F | Statistics (p-1) F ∧ ∀ b,Relative (n+1) (d+bars b) (F b)}
  zero_mem' := by
    refine ⟨?_,fun b=>Relative.zero _⟩
    intro i j h b
    simp
  add_mem' := by
    intro F G hF hG
    refine ⟨?_,fun b=>(hF.2 b).add (hG.2 b)⟩
    intro i j h b
    simp only [Pi.add_apply,map_add,hF.1 i j h b,hG.1 i j h b,mul_add]
  smul_mem' := by
    intro c F hF
    refine ⟨?_,fun b=>?_⟩
    · intro i j h b
      simp only [Pi.smul_apply,map_smul,hF.1 i j h b,mul_smul_comm]
    · change Relative (n+1) (d+bars b) (c • F b)
      rw [← C_mul']
      exact (hF.2 b).scale c

theorem actual_local_degree {n p d : ℕ} {F : Wave (n+1)}
    (hF : F∈actualLocalSpace n p d) : Degree d F :=
  fun b=> (hF.2 b).grade

theorem actual_local_stats {n p d : ℕ} {F : Wave (n+1)}
    (hF : F∈actualLocalSpace n p d) : Statistics (p-1) F := hF.1

def sliceWaveLinear {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Index b) (w : Pattern b) : Wave s→ₗ[ℂ] Wave a where
  toFun := clusterSliceWave r v w
  map_add' F G := by
    funext u
    simp only [clusterSliceWave,Pi.add_apply,cluster_right_slice_add]
  map_smul' c F := by
    funext u
    simp only [clusterSliceWave,Pi.smul_apply,cluster_right_slice_smul,RingHom.id_apply]

def flipClusterEquiv {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s) : Fin b ⊕ Fin a ≃ Fin s :=
  (Equiv.sumComm (Fin b) (Fin a)).trans r

def actualJointSpace (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    Submodule ℂ (actualWaveDegreeSpace 5 (4*(p-1))) :=
  (⨅ v : Index 2,⨅ w : Pattern 2,
      (actualLocalSpace 2 p (3*(p-1))).comap
        ((sliceWaveLinear r v w).comp (actualWaveDegreeSpace 5 (4*(p-1))).subtype)) ⊓
    (⨅ v : Index 3,⨅ w : Pattern 3,
      (actualLocalSpace 1 p (p-1)).comap
        ((sliceWaveLinear (flipClusterEquiv r) v w).comp
          (actualWaveDegreeSpace 5 (4*(p-1))).subtype))

theorem actual_joint_north_slice {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5}
    (F : actualJointSpace p r) (v : Index 2) (w : Pattern 2) :
    clusterSliceWave r v w F.val.val ∈ actualLocalSpace 2 p (3*(p-1)) := by
  have h : F.val∈actualJointSpace p r := F.prop
  simp only [actualJointSpace,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap] at h
  exact h.1 v w

theorem actual_joint_south_slice {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5}
    (F : actualJointSpace p r) (v : Index 3) (w : Pattern 3) :
    clusterSliceWave (flipClusterEquiv r) v w F.val.val ∈ actualLocalSpace 1 p (p-1) := by
  have h : F.val∈actualJointSpace p r := F.prop
  simp only [actualJointSpace,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap] at h
  exact h.2 v w

end
end FQHEResearch.StaticD05
