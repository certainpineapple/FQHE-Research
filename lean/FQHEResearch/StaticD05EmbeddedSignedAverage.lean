import FQHEResearch.StaticD05RestrictedClusterPermutation
import FQHEResearch.StaticD05ContactConvexAverage

/-! Actual signed average over embedded local particle permutations,
with exact genuine slice transport and both internal contact bounds. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 JainA08Orbit MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

def embeddedSignedAverage (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ) (F : Wave s) : Wave s :=
  ((Fintype.card (Equiv.Perm (Fin a)):ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin a),character p σ • relabelWave (clusterPerm r σ) F

theorem embedded_signed_average_slice (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ)
    (F : Wave s) (v : Index b) (w : Pattern b) :
    clusterSliceWave r v w (embeddedSignedAverage r p F)=
      signedWaveAverage p (clusterSliceWave r v w F) := by
  change sliceWaveLinear r v w (embeddedSignedAverage r p F)=_
  unfold embeddedSignedAverage signedWaveAverage
  simp only [map_smul,map_sum]
  change _ = ((Fintype.card (Equiv.Perm (Fin a)):ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin a),character p σ • relabelWave σ (clusterSliceWave r v w F)
  apply congrArg (fun G : Wave a=>((Fintype.card (Equiv.Perm (Fin a)):ℂ)⁻¹) • G)
  refine Finset.sum_congr rfl fun σ _=> ?_
  rw [show sliceWaveLinear r v w (relabelWave (clusterPerm r σ) F)=
    relabelWave σ (clusterSliceWave r v w F) from cluster_relabel_wave_slice r σ v w F]

theorem relabel_wave_degree (σ : Equiv.Perm (Fin s)) {M : ℕ}
    {F : Wave s} (hF : Degree M F) : Degree M (relabelWave σ F) := by
  intro z
  change (rename σ (F (z∘σ))).IsHomogeneous (M+bars z)
  simpa only [bars_relabel_wave σ z] using IsHomogeneous.rename_isHomogeneous (hF (z∘σ))

theorem embedded_signed_average_degree (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ)
    {M : ℕ} {F : Wave s} (hF : Degree M F) : Degree M (embeddedSignedAverage r p F) := by
  have hσ (σ : Equiv.Perm (Fin a)) :
      relabelWave (clusterPerm r σ) F∈actualWaveDegreeSpace s M :=
    relabel_wave_degree _ hF
  have H : embeddedSignedAverage r p F∈actualWaveDegreeSpace s M := by
    unfold embeddedSignedAverage
    apply (actualWaveDegreeSpace s M).smul_mem
    exact Submodule.sum_mem _ fun σ _=>(actualWaveDegreeSpace s M).smul_mem _ (hσ σ)
  exact H

theorem embedded_signed_average_contact_bound (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact i j p (embeddedSignedAverage r p F) ≤
      ((Fintype.card (Equiv.Perm (Fin a)):ℝ)⁻¹)*
        ∑ σ : Equiv.Perm (Fin a),contact i j p (relabelWave (clusterPerm r σ) F) := by
  unfold embeddedSignedAverage
  have H := actual_contact_average_le hp hne
    (fun σ : Equiv.Perm (Fin a)=>character p σ • relabelWave (clusterPerm r σ) F)
  simpa only [actual_contact_smul hp hne,physical_character_norm,one_pow,one_mul] using H

theorem embedded_signed_average_right_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin b} (hne : i≠j) (F : Wave s) :
    contact (clusterRight r i) (clusterRight r j) p (embeddedSignedAverage r p F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  have hi : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  have hne' : clusterRight r i≠clusterRight r j := fun h=>hne (hi h)
  have H := embedded_signed_average_contact_bound r hp hne' F
  have he (σ : Equiv.Perm (Fin a)) :
      contact (clusterRight r i) (clusterRight r j) p (relabelWave (clusterPerm r σ) F)=
        contact (clusterRight r i) (clusterRight r j) p F := by
    simpa only [clusterPerm_right] using relabel_contact (clusterPerm r σ) hne' hp F
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have hN : (Fintype.card (Equiv.Perm (Fin a)):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc,inv_mul_cancel₀ hN,one_mul] at H
  exact H

end
end FQHEResearch.StaticD05
