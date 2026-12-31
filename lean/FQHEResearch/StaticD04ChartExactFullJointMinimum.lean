import FQHEResearch.StaticD04ChartJointCOMContract

/-! Exact full joint affine lift set image, including both independent
cluster degree/statistics constraints and prescribed all-low product.
The source of every allowed correlated lift is a complex matrix. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def jointFullLifts (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (l d e : ℕ) (f : P s) : Set (Wave s) :=
  {F | F (fun _=>false)=f ∧
    (∀ v w,Statistics l (clusterSliceWave r v w F) ∧ Degree d (clusterSliceWave r v w F)) ∧
    (∀ v w,Statistics l (clusterSliceWave (flipClusterEquiv r) v w F) ∧
      Degree e (clusterSliceWave (flipClusterEquiv r) v w F))}

theorem normalized_basis_factor (p : ℕ) (u : ι → Word (a+1)) (i : ι) :
    normalizedBasis p u i=localNormFactor (a+1) • basisGuiding p u i := by
  unfold normalizedBasis normalizedGuiding basisGuiding
  congr 1
  funext w
  simp [guidingSigned,guidingSuperpose,complexSignedGuiding,Fintype.sum_prod_type,assign,signed]

theorem normalized_chart_tensor_factor (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (p : ℕ)
    (u : ι → Word (a+1)) (v : κ → Word (b+1)) (z : ι → κ → ℂ) :
    normalizedJointChart r p u v z =
      (localNormFactor (a+1)*localNormFactor (b+1)) • chartTensor r p u v z := by
  unfold normalizedJointChart chartTensor
  funext w
  simp only [Finset.sum_apply,Pi.smul_apply,Finset.smul_sum,clusterTensorLift,
    normalized_complex_basis_sum,normalized_basis_factor,map_sum,map_smul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul]
  ring_nf

theorem chart_tensor_scalar (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (p : ℕ)
    (u : ι → Word (a+1)) (v : κ → Word (b+1)) (z : ι → κ → ℂ) (c : ℂ) :
    chartTensor r p u v (fun i j=>c*z i j)=c • chartTensor r p u v z := by
  unfold chartTensor
  simp only [Finset.smul_sum,smul_smul]

theorem normalized_joint_spans_full (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    {u : ι → Word (a+1)} {v : κ → Word (b+1)} (hu : Basis l d u) (hv : Basis l e v)
    {f : P s} {F : Wave s} (hF : F∈jointFullLifts r l d e f) :
    ∃ z,normalizedJointChart r (l+1) u v z=F := by
  obtain ⟨z,hz⟩:=full_complex_tensor_spans r hu hv F
    (fun v w=>(hF.2.1 v w).1) (fun v w=>(hF.2.1 v w).2)
    (fun v w=>(hF.2.2 v w).1) (fun v w=>(hF.2.2 v w).2)
  let c := localNormFactor (a+1)*localNormFactor (b+1)
  have hc : c≠0 := mul_ne_zero (local_norm_factor_ne _) (local_norm_factor_ne _)
  refine ⟨fun i j=>c⁻¹*z i j,?_⟩
  rw [normalized_chart_tensor_factor,chart_tensor_scalar]
  change c • (c⁻¹ • chartTensor r (l+1) u v z)=F
  rw [← mul_smul,mul_inv_cancel₀ hc,one_smul,hz]

theorem local_degree_stats_sum {m : ℕ} {T : Type} (S : Finset T) (F : T → Wave (m+1))
    (hs : ∀ i∈S,Statistics l (F i)) (hd : ∀ i∈S,Degree d (F i)) :
    Statistics l (∑ i∈S,F i) ∧ Degree d (∑ i∈S,F i) := by
  constructor
  · intro i j hne w
    simp only [Finset.sum_apply,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq=>hs q hq i j hne w
  · intro w
    simp only [Finset.sum_apply]
    exact IsHomogeneous.sum _ _ _ fun q hq=>hd q hq w

theorem normalized_joint_left_slice {u : ι → Word (a+1)} {v : κ → Word (b+1)}
    (hu : Basis l d u) (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℂ)
    (m : StaticD04.Index (b+1)) (w : Pattern (b+1)) :
    Statistics l (clusterSliceWave r m w (normalizedJointChart r (l+1) u v z)) ∧
    Degree d (clusterSliceWave r m w (normalizedJointChart r (l+1) u v z)) := by
  unfold normalizedJointChart
  have he : clusterSliceWave r m w
      (∑ j,clusterTensorLift r (normalizedComplexGuiding (l+1) u (fun i=>z i j))
        (normalizedBasis (l+1) v j)) =
      ∑ j, coeff m (normalizedBasis (l+1) v j w) •
        normalizedComplexGuiding (l+1) u (fun i=>z i j) := by
    change sliceWaveLinear r m w _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _=>cluster_tensor_slice_wave r m w _ _
  rw [he]
  apply local_degree_stats_sum
  · intro j _
    rw [normalized_complex_repr,← complex_signed_scale]
    exact complex_signed_statistics _ _
  · intro j _
    rw [normalized_complex_repr,← complex_signed_scale]
    exact complex_signed_degree _ hu.degree _

theorem normalized_joint_full_image {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) :
    jointFullLifts r l d e (jointBare A B r) =
      normalizedJointChart r (l+1) A.words B.words ''
        StaticD04.ChartBinding.bothComplex A.localBlock.low B.localBlock.low A.input B.input := by
  ext F
  constructor
  · intro hF
    obtain ⟨z,hz⟩:=normalized_joint_spans_full r A.basis B.basis hF
    exact ⟨z,joint_fixed_low_necessary A B r z (by rw [hz]; exact hF.1),hz⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨joint_fixed_low_sufficient A B r z hz,
      fun m w=>normalized_joint_left_slice A.basis r z m w,?_⟩
    intro m w
    rw [normalized_joint_flip r]
    exact normalized_joint_left_slice B.basis _ _ _ _

theorem exact_full_joint_minimum {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) :
    minimum (jointPhysicalEnergy r (l+1)) (jointFullLifts r l d e (jointBare A B r)) =
      minimum (Block.internal A.localBlock B.localBlock 0) (Block.allowed A.localBlock B.localBlock) := by
  rw [normalized_joint_full_image A B r]
  unfold minimum
  rw [Set.image_image]
  have he : (fun z : ι → κ → ℂ=>jointPhysicalEnergy r (l+1)
      (normalizedJointChart r (l+1) A.words B.words z)) =
      StaticD04.ChartBinding.complexJointCost (Block.internal A.localBlock B.localBlock 0) :=
    funext (exact_joint_chart_energy A B r)
  rw [he]
  exact StaticD04.ChartBinding.exact_complex_both_minimum _
    (Block.internal_form _ _) _ _ _ _

end
end FQHEResearch.StaticD05.ChartBinding
