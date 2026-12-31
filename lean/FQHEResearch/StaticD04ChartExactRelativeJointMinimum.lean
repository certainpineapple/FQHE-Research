import FQHEResearch.StaticD04ChartExactFullJointMinimum

/-! Full and relative correlated joint minima are exactly equal.
Project both local COM oscillators: every internal pair decreases,
the fixed product remains unchanged, and every physical local slice
is relative with original degree and exchange symmetry. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def jointRelativeLifts (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (l d e : ℕ) (f : P s) : Set (Wave s) :=
  {F | F (fun _=>false)=f ∧
    (∀ v w,clusterSliceWave r v w F∈actualLocalSpace a (l+1) d) ∧
    (∀ v w,clusterSliceWave (flipClusterEquiv r) v w F∈actualLocalSpace b (l+1) e)}

theorem joint_relative_subset_full (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (f : P s) :
    jointRelativeLifts r l d e f⊆jointFullLifts r l d e f := by
  intro F hF
  exact ⟨hF.1,fun v w=>⟨by simpa using actual_local_stats (hF.2.1 v w),
    actual_local_degree (hF.2.1 v w)⟩,fun v w=>⟨by simpa using actual_local_stats (hF.2.2 v w),
    actual_local_degree (hF.2.2 v w)⟩⟩

theorem tensor_slice_relative_sum {T : Type} (S : Finset T)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (F : T → Wave (a+1)) (G : T → Wave (b+1))
    (hF : ∀ t∈S,F t∈actualLocalSpace a (l+1) d)
    (hG : ∀ t∈S,G t∈actualLocalSpace b (l+1) e) :
    (∀ v w,clusterSliceWave r v w (∑ t∈S,clusterTensorLift r (F t) (G t))∈actualLocalSpace a (l+1) d) ∧
    (∀ v w,clusterSliceWave (flipClusterEquiv r) v w (∑ t∈S,clusterTensorLift r (F t) (G t))∈actualLocalSpace b (l+1) e) := by
  constructor
  · intro v w
    change sliceWaveLinear r v w _∈_
    rw [map_sum]
    exact Submodule.sum_mem _ fun t ht=>by
      change clusterSliceWave r v w (clusterTensorLift r (F t) (G t))∈_
      rw [cluster_tensor_slice_wave]
      exact (actualLocalSpace a (l+1) d).smul_mem _ (hF t ht)
  · intro v w
    change sliceWaveLinear (flipClusterEquiv r) v w _∈_
    rw [map_sum]
    exact Submodule.sum_mem _ fun t ht=>by
      change clusterSliceWave (flipClusterEquiv r) v w (clusterTensorLift r (F t) (G t))∈_
      rw [← cluster_tensor_flip r (F t) (G t),cluster_tensor_slice_wave]
      exact (actualLocalSpace b (l+1) e).smul_mem _ (hG t ht)

theorem both_com_to_relative {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : Axis (a+1)) (v : Axis (b+1))
    (hu : dot u u=1) (hv : dot v v=1) (hc : ∀ i j,u i=u j) (hd : ∀ i j,v i=v j)
    (hf : Relative (a+1) d f) (hg : Relative (b+1) e g)
    {F : Wave s} (hF : F∈jointFullLifts r l d e (jointBare A B r)) :
    embeddedCOMProject (flipClusterEquiv r) v (embeddedCOMProject r u F) ∈
      jointRelativeLifts r l d e (jointBare A B r) := by
  have hfu : lower u (localNormFactor (a+1) • f)=0 := by
    have H : lower u f=0 := by simpa using relative_cluster_vacuum hf (id : Fin (a+1)→Fin (a+1)) u hc
    rw [map_smul,H,smul_zero]
  have hgv : lower v (localNormFactor (b+1) • g)=0 := by
    have H : lower v g=0 := by simpa using relative_cluster_vacuum hg (id : Fin (b+1)→Fin (b+1)) v hd
    rw [map_smul,H,smul_zero]
  have h1 := embedded_com_fixed_product r u hu hfu (localNormFactor (b+1) • g) hF.1
  have h2 : embeddedCOMProject r u F (fun _=>false) =
      rename (clusterLeft (flipClusterEquiv r)) (localNormFactor (b+1) • g) *
      rename (clusterRight (flipClusterEquiv r)) (localNormFactor (a+1) • f) := by
    rw [h1,hF.1,jointBare,flip_cluster_left,flip_cluster_right,mul_comm]
  have h3 := embedded_com_fixed_product (flipClusterEquiv r) v hv hgv (localNormFactor (a+1) • f) h2
  refine ⟨h3.trans (h1.trans hF.1),?_⟩
  obtain ⟨z,hz⟩:=normalized_joint_spans_full r A.basis B.basis hF
  rw [← hz]
  unfold normalizedJointChart
  rw [embedded_com_sum]
  simp only [embedded_com_tensor,embedded_com_sum,embedded_com_tensor_right]
  apply tensor_slice_relative_sum
  · intro j _
    have hL : Statistics l (normalizedComplexGuiding (l+1) A.words (fun i=>z i j)) := by
      rw [normalized_complex_repr]
      exact complex_signed_statistics _ _
    have hD : Degree d (normalizedComplexGuiding (l+1) A.words (fun i=>z i j)) := by
      rw [normalized_complex_repr]
      exact complex_signed_degree _ A.basis.degree _
    exact ⟨by simpa using uniform_com_stats u hc hL,uniform_com_relative u hu hc hD⟩
  · intro j _
    have he : normalizedBasis (l+1) B.words j =
        normalizedComplexGuiding (l+1) B.words (fun k=>if k=j then 1 else 0) := by
      rw [normalized_complex_basis_sum]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro k _ hk; simp [hk]
    rw [he]
    have hR : Statistics l (normalizedComplexGuiding (l+1) B.words (fun k=>if k=j then 1 else 0)) := by
      rw [normalized_complex_repr]
      exact complex_signed_statistics _ _
    have hD : Degree e (normalizedComplexGuiding (l+1) B.words (fun k=>if k=j then 1 else 0)) := by
      rw [normalized_complex_repr]
      exact complex_signed_degree _ B.basis.degree _
    exact ⟨by simpa using uniform_com_stats v hd hR,uniform_com_relative v hv hd hD⟩

theorem exact_relative_joint_minimum {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : Axis (a+1)) (v : Axis (b+1))
    (hu : dot u u=1) (hv : dot v v=1) (hc : ∀ i j,u i=u j) (hd : ∀ i j,v i=v j)
    (hf : Relative (a+1) d f) (hg : Relative (b+1) e g) :
    minimum (jointPhysicalEnergy r (l+1)) (jointRelativeLifts r l d e (jointBare A B r)) =
      minimum (Block.internal A.localBlock B.localBlock 0) (Block.allowed A.localBlock B.localBlock) := by
  rw [← exact_full_joint_minimum A B r]
  have hne : (jointFullLifts r l d e (jointBare A B r)).Nonempty := by
    rw [normalized_joint_full_image A B r]
    exact ⟨_,⟨fun i j=>((A.input i*B.input j:ℝ):ℂ),fun _ _ _ _=>rfl,rfl⟩⟩
  have hr : (jointRelativeLifts r l d e (jointBare A B r)).Nonempty := by
    obtain ⟨F,hF⟩:=hne
    exact ⟨_,both_com_to_relative A B r u v hu hv hc hd hf hg hF⟩
  have hnon (F : Wave s) : 0≤jointPhysicalEnergy r (l+1) F :=
    add_nonneg (Finset.sum_nonneg fun q _=>contact_nonneg _ _ _) (Finset.sum_nonneg fun q _=>contact_nonneg _ _ _)
  apply le_antisymm
  · apply le_minimum hne
    intro F hF
    exact (minimum_le (fun F _=>hnon F)
      (both_com_to_relative A B r u v hu hv hc hd hf hg hF)).trans
      (both_com_contract r u v hu hv hc hd (l+1) F)
  · apply le_minimum hr
    intro F hF
    exact minimum_le (fun F _=>hnon F) (joint_relative_subset_full r _ hF)

end
end FQHEResearch.StaticD05.ChartBinding
