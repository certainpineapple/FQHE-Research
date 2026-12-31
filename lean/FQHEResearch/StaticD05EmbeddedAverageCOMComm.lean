import FQHEResearch.StaticD05EmbeddedSignedAverage

/-! Vacuum projection along a permutation-invariant axis commutes
with actual restricted statistical averaging. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial JainA08Orbit
noncomputable section

variable {a b s : ℕ}

theorem invariant_axis_linear_rename (v : Axis s) (σ : Equiv.Perm (Fin s))
    (h : ∀ i,v (σ i)=v i) : rename σ (linear v)=linear v := by
  unfold linear
  simp only [map_sum,map_mul,rename_C,rename_X]
  calc
    _ = ∑ i,C (v (σ i):ℂ)*X (σ i) :=
      Finset.sum_congr rfl fun i _=>by rw [h]
    _ = _ := Equiv.sum_comp σ (fun i=>C (v i:ℂ)*X i)

theorem invariant_axis_vacuum_rename (v : Axis s) (σ : Equiv.Perm (Fin s))
    (h : ∀ i,v (σ i)=v i) (f : P s) :
    axisVacuum v (rename σ f)=rename σ (axisVacuum v f) := by
  have H : (axisVacuum v).comp (rename σ).toRingHom =
      (rename σ).toRingHom.comp (axisVacuum v) := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro i
      change axisVacuum v (rename σ (X i))=rename σ (axisVacuum v (X i))
      rw [rename_X,axisVacuum_X,axisVacuum_X,map_sub,map_mul,rename_X,rename_C,
        invariant_axis_linear_rename v σ h,h i]
  exact DFunLike.congr_fun H f

theorem vacuum_embedded_average_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis s) (p : ℕ)
    (h : ∀ σ : Equiv.Perm (Fin a),∀ i,v (clusterPerm r σ i)=v i)
    (F : Wave s) :
    (fun z=>axisVacuum v (embeddedSignedAverage r p F z)) =
      embeddedSignedAverage r p (fun z=>axisVacuum v (F z)) := by
  funext z
  unfold embeddedSignedAverage
  simp only [Pi.smul_apply,Finset.sum_apply,axisVacuum_smul,map_sum,relabelWave,
    invariant_axis_vacuum_rename v _ (h _)]

theorem cluster_axis_invariant_own (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis a) (hv : ∀ i j,v i=v j) (σ : Equiv.Perm (Fin a)) (i : Fin s) :
    clusterAxis r v (clusterPerm r σ i)=clusterAxis r v i := by
  obtain ⟨x,rfl⟩ := r.surjective i
  cases x with
  | inl j =>
    change clusterAxis r v (clusterPerm r σ (clusterLeft r j))=clusterAxis r v (clusterLeft r j)
    simp only [clusterPerm_left,clusterAxis_left]
    exact hv _ _
  | inr j =>
    change clusterAxis r v (clusterPerm r σ (clusterRight r j))=clusterAxis r v (clusterRight r j)
    rw [clusterPerm_right]

theorem cluster_axis_invariant_opposite (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Axis b) (σ : Equiv.Perm (Fin a)) (i : Fin s) :
    clusterAxis (flipClusterEquiv r) v (clusterPerm r σ i)=clusterAxis (flipClusterEquiv r) v i := by
  obtain ⟨x,rfl⟩ := r.surjective i
  cases x with
  | inl j =>
    change clusterAxis (flipClusterEquiv r) v (clusterPerm r σ (clusterLeft r j))=
      clusterAxis (flipClusterEquiv r) v (clusterLeft r j)
    rw [clusterPerm_left]
    change clusterAxis (flipClusterEquiv r) v (clusterRight (flipClusterEquiv r) (σ j))=
      clusterAxis (flipClusterEquiv r) v (clusterRight (flipClusterEquiv r) j)
    simp
  | inr j =>
    change clusterAxis (flipClusterEquiv r) v (clusterPerm r σ (clusterRight r j))=
      clusterAxis (flipClusterEquiv r) v (clusterRight r j)
    rw [clusterPerm_right]

end
end FQHEResearch.StaticD05
