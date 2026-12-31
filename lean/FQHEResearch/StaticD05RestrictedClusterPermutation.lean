import FQHEResearch.StaticD05EmbeddedCOMCommutation
import FQHEResearch.StaticD05SignedWholeWaveAverage

/-! Genuine restricted particle permutations: an actual local
permutation is conjugated into the full labelled particle space,
fixing every spectator particle and its cyclotron pattern. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def clusterPerm (r : Fin a ⊕ Fin b ≃ Fin s) (σ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin s) :=
  r.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin b))).trans r)

@[simp] theorem clusterPerm_left (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (i : Fin a) :
    clusterPerm r σ (clusterLeft r i)=clusterLeft r (σ i) := by
  simp [clusterPerm,clusterLeft,Function.comp_def]

@[simp] theorem clusterPerm_right (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (j : Fin b) :
    clusterPerm r σ (clusterRight r j)=clusterRight r j := by
  simp [clusterPerm,clusterRight,Function.comp_def]

theorem cluster_perm_rename_left (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (f : P a) :
    rename (clusterPerm r σ) (rename (clusterLeft r) f)=
      rename (clusterLeft r) (rename σ f) := by
  rw [rename_rename,rename_rename]
  have h : (clusterPerm r σ : Fin s → Fin s) ∘ clusterLeft r = clusterLeft r ∘ σ :=
    funext (clusterPerm_left r σ)
  rw [h]

theorem cluster_perm_rename_right (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (g : P b) :
    rename (clusterPerm r σ) (rename (clusterRight r) g)=rename (clusterRight r) g := by
  rw [rename_rename]
  have h : (clusterPerm r σ : Fin s → Fin s) ∘ clusterRight r = clusterRight r :=
    funext (clusterPerm_right r σ)
  rw [h]

theorem cluster_perm_slice (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (v : Index b) (f : P s) :
    clusterRightSlice r v (rename (clusterPerm r σ) f)=rename σ (clusterRightSlice r v f) :=
  cluster_right_slice_transport r (rename (clusterPerm r σ)).toRingHom (rename σ).toRingHom
    (cluster_perm_rename_left r σ) (cluster_perm_rename_right r σ) v f

theorem cluster_pattern_perm (r : Fin a ⊕ Fin b ≃ Fin s) (σ : Equiv.Perm (Fin a))
    (u : Pattern a) (w : Pattern b) :
    clusterPattern r u w ∘ clusterPerm r σ=clusterPattern r (u∘σ) w := by
  apply cluster_pattern_ext r
  · funext i
    simp only [Function.comp_apply,clusterPerm_left,clusterPattern_left]
  · funext j
    simp only [Function.comp_apply,clusterPerm_right,clusterPattern_right]

theorem cluster_relabel_wave_slice (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (v : Index b) (w : Pattern b) (F : Wave s) :
    clusterSliceWave r v w (relabelWave (clusterPerm r σ) F)=
      relabelWave σ (clusterSliceWave r v w F) := by
  funext u
  simp only [clusterSliceWave,relabelWave,cluster_perm_slice,cluster_pattern_perm]

end
end FQHEResearch.StaticD05
