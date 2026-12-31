import FQHEResearch.StaticD05EmbeddedSignedAverage

/-! Bidegree projection commutes with the genuine restricted
permutation average. The spectator degree is unchanged. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section
variable {a b s : ℕ}

private theorem signed_wave_average_zero_local (p : ℕ) : signedWaveAverage p (0 : Wave a)=0 := by
  unfold signedWaveAverage
  have H (σ : Equiv.Perm (Fin a)) : relabelWave σ (0 : Wave a)=0 := by
    funext w
    simp [relabelWave]
  simp only [H,smul_zero,Finset.sum_const_zero]

theorem embedded_average_bidegree_left_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (p e : ℕ) (F : Wave s) :
    clusterDegreeProject r e (embeddedSignedAverage r p F)=
      embeddedSignedAverage r p (clusterDegreeProject r e F) := by
  apply cluster_slice_wave_ext r
  intro v w
  rw [cluster_degree_project_slice,embedded_signed_average_slice,
    embedded_signed_average_slice,cluster_degree_project_slice]
  split_ifs
  · rfl
  · rw [signed_wave_average_zero_local]

theorem embedded_average_bidegree_right_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (p : ℕ) {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F) :
    clusterDegreeProject r e (embeddedSignedAverage (flipClusterEquiv r) p F)=
      embeddedSignedAverage (flipClusterEquiv r) p (clusterDegreeProject r e F) := by
  rw [cluster_degree_project_flip r (embedded_signed_average_degree _ _ hF),
    cluster_degree_project_flip r hF]
  exact embedded_average_bidegree_left_comm _ p d F

end
end FQHEResearch.StaticD05
