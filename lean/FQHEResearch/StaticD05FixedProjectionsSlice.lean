import FQHEResearch.StaticD05EmbeddedAverageBidegreeComm
import FQHEResearch.StaticD05EmbeddedAverageCOMComm
import FQHEResearch.StaticD05EmbeddedAveragesComm

/-! Concrete fixed point characterization: when a genuine global wave
is fixed by the physical local degree, center and statistics
projections, every actual spectator slice belongs to its local
relative exchange sector. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {n b s : ℕ}

theorem cluster_slice_grade_of_degree (r : Fin (n+1) ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F)
    (v : Index b) (w : Pattern b) (hv : (∑ j,v j)=e+bars w)
    (u : Pattern (n+1)) : (clusterSliceWave r v w F u).IsHomogeneous (d+bars u) := by
  have h := cluster_right_slice_grade r v (hF (clusterPattern r u w))
  have hb : bars (clusterPattern r u w)=bars u+bars w := by
    rw [bars_cluster_split r]
    have hL : clusterPattern r u w ∘ clusterLeft r=u := funext (clusterPattern_left r u w)
    have hR : clusterPattern r u w ∘ clusterRight r=w := funext (clusterPattern_right r u w)
    rw [hL,hR]
  rw [hb,hv,show d+e+(bars u+bars w)-(e+bars w)=d+bars u by omega] at h
  exact h

theorem fixed_projections_slice_mem (r : Fin (n+1) ⊕ Fin b ≃ Fin s)
    (p : ℕ) {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F)
    (ctr : Axis (n+1)) (hc : dot ctr ctr=1) (hconst : ∀ i j,ctr i=ctr j)
    (hB : clusterDegreeProject r e F=F)
    (hC : embeddedCOMProject r ctr F=F)
    (hS : embeddedSignedAverage r p F=F)
    (v : Index b) (w : Pattern b) :
    clusterSliceWave r v w F∈actualLocalSpace n p d := by
  by_cases hv : (∑ j,v j)=e+bars w
  · refine ⟨?_,fun u=>?_⟩
    · have H := embedded_signed_average_slice r p F v w
      rw [hS] at H
      rw [H]
      exact signed_wave_average_statistics p _
    · have H := congrFun (embedded_com_slice r ctr v w F) u
      rw [hC] at H
      rw [H]
      exact axisVacuum_relative ctr hc hconst (cluster_slice_grade_of_degree r hF v w hv u)
  · have H := cluster_degree_project_slice r e F v w
    rw [hB,if_neg hv] at H
    rw [H]
    exact (actualLocalSpace n p d).zero_mem

theorem cluster_degree_project_idem (r : Fin (n+1) ⊕ Fin b ≃ Fin s)
    (e : ℕ) (F : Wave s) :
    clusterDegreeProject r e (clusterDegreeProject r e F)=clusterDegreeProject r e F := by
  apply cluster_slice_wave_ext r
  intro v w
  rw [cluster_degree_project_slice,cluster_degree_project_slice]
  split_ifs <;> rfl

theorem embedded_com_project_idem (r : Fin (n+1) ⊕ Fin b ≃ Fin s)
    (ctr : Axis (n+1)) (hc : dot ctr ctr=1) (F : Wave s) :
    embeddedCOMProject r ctr (embeddedCOMProject r ctr F)=embeddedCOMProject r ctr F := by
  funext z
  exact axisVacuum_of_lower_zero _ ((cluster_axis_dot r ctr ctr).trans hc)
    (axisVacuum_lower _ ((cluster_axis_dot r ctr ctr).trans hc) (F z))

theorem signed_wave_average_idem (p : ℕ) (F : Wave (n+1)) :
    signedWaveAverage p (signedWaveAverage p F)=signedWaveAverage p F := by
  let G := signedWaveAverage p F
  change ((Fintype.card (Equiv.Perm (Fin (n+1))):ℂ)⁻¹) •
    (∑ σ : Equiv.Perm (Fin (n+1)),JainA08Orbit.character p σ • relabelWave σ G)=G
  have H (σ : Equiv.Perm (Fin (n+1))) :
      relabelWave σ G=JainA08Orbit.character p σ • G := signed_wave_average_character p F σ
  simp only [H,smul_smul,JainA08Orbit.character_square,one_smul,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

theorem embedded_signed_average_idem (r : Fin (n+1) ⊕ Fin b ≃ Fin s)
    (p : ℕ) (F : Wave s) :
    embeddedSignedAverage r p (embeddedSignedAverage r p F)=embeddedSignedAverage r p F := by
  apply cluster_slice_wave_ext r
  intro v w
  rw [embedded_signed_average_slice,embedded_signed_average_slice]
  rw [signed_wave_average_idem]

end
end FQHEResearch.StaticD05
