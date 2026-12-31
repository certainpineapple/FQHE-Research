import FQHEResearch.StaticD04ChartComplexBasisSpan
import FQHEResearch.StaticD05ActualJointFeasibleTensor
import FQHEResearch.StaticD05EmbeddedCOMCommutation

/-! Full two-cluster coefficient-space decomposition, not a product
lift ansatz. First reconstruct every left slice in the complete
complex occupation basis, then reconstruct its right coefficient wave.
Every allowed correlated lift is included. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def basisGuiding (p : ℕ) (u : ι → Word (a+1)) (i : ι) : Wave (a+1) :=
  by classical exact complexSignedGuiding p u (fun j=>if j=i then 1 else 0)

theorem complex_guiding_basis_sum (p : ℕ) (u : ι → Word (a+1)) (x : ι → ℂ) :
    complexSignedGuiding p u x = ∑ i,x i • basisGuiding p u i := by
  classical
  funext z
  simp only [complexSignedGuiding,basisGuiding,Finset.sum_apply,Pi.smul_apply,
    Finset.smul_sum,smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _=>?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _=>?_
  rw [Finset.sum_eq_single_of_mem a' (Finset.mem_univ _)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]

def leftCoefficientWave (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : ι → Word (a+1)) (F : Wave s) (i : ι) : Wave (b+1) :=
  (1/(repetitions (u i):ℂ)) •
    clusterSliceWave (flipClusterEquiv r) (powersOf (u i)) (profile (u i)) F

theorem left_coefficient_read (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : ι → Word (a+1)) (F : Wave s) (i : ι)
    (v : StaticD04.Index (b+1)) (w : Pattern (b+1)) :
    coeff v (leftCoefficientWave r u F i w) =
      StaticD03.Chart.read (clusterSliceWave r v w F) (u i)/(repetitions (u i):ℂ) := by
  simp only [leftCoefficientWave,Pi.smul_apply,coeff_smul,smul_eq_mul,
    clusterSliceWave,StaticD03.Chart.read,cluster_right_slice_coeff]
  have he : clusterPattern (flipClusterEquiv r) w (profile (u i)) =
      clusterPattern r (profile (u i)) w := by
    apply cluster_pattern_ext r
    · funext k
      change clusterPattern (flipClusterEquiv r) w (profile (u i))
        (clusterRight (flipClusterEquiv r) k)=clusterPattern r (profile (u i)) w (clusterLeft r k)
      rw [clusterPattern_right,clusterPattern_left]
    · funext k
      change clusterPattern (flipClusterEquiv r) w (profile (u i))
        (clusterLeft (flipClusterEquiv r) k)=clusterPattern r (profile (u i)) w (clusterRight r k)
      rw [clusterPattern_left,clusterPattern_right]
  have hm : clusterExponent (flipClusterEquiv r) v (powersOf (u i)) =
      clusterExponent r (powersOf (u i)) v := by
    ext k
    obtain ⟨j,rfl⟩:=r.surjective k
    cases j with
    | inl j =>
      change clusterExponent (flipClusterEquiv r) v (powersOf (u i))
        (clusterRight (flipClusterEquiv r) j)=clusterExponent r (powersOf (u i)) v (clusterLeft r j)
      rw [clusterExponent_right,clusterExponent_left]
    | inr j =>
      change clusterExponent (flipClusterEquiv r) v (powersOf (u i))
        (clusterLeft (flipClusterEquiv r) j)=clusterExponent r (powersOf (u i)) v (clusterRight r j)
      rw [clusterExponent_left,clusterExponent_right]
  rw [he,hm]
  ring

theorem left_cluster_reconstruct (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    {u : ι → Word (a+1)} (hu : Basis l d u) (F : Wave s)
    (hs : ∀ v w,Statistics l (clusterSliceWave r v w F))
    (hd : ∀ v w,Degree d (clusterSliceWave r v w F)) :
    F = ∑ i,clusterTensorLift r (basisGuiding (l+1) u i) (leftCoefficientWave r u F i) := by
  classical
  apply cluster_slice_wave_ext r
  intro v w
  obtain ⟨x,hx⟩:=complex_guiding_spans hu (hs v w) (hd v w)
  rw [← hx,complex_guiding_basis_sum]
  have hcol (i : ι) : coeff v (leftCoefficientWave r u F i w)=x i := by
    rw [left_coefficient_read,← hx,complex_signed_rep_read hu.separated]
    field_simp [Nat.cast_ne_zero.mpr (repetitions_pos (u i)).ne']
  change (∑ i : ι,x i • basisGuiding (l+1) u i) =
    sliceWaveLinear r v w (∑ i : ι,clusterTensorLift r (basisGuiding (l+1) u i) (leftCoefficientWave r u F i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  change _=clusterSliceWave r v w (clusterTensorLift r (basisGuiding (l+1) u i) (leftCoefficientWave r u F i))
  rw [cluster_tensor_slice_wave,hcol]

end
end FQHEResearch.StaticD05.ChartBinding
