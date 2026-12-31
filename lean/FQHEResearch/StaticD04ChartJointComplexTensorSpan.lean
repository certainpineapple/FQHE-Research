import FQHEResearch.StaticD04ChartJointFullTensorReconstruct
import FQHEResearch.StaticD04ChartComplexOccupationGram

/-! Both complete occupation bases span the whole joint
degree/statistics sector. The coefficients may be any complex matrix. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def chartTensor (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (p : ℕ)
    (u : ι → Word (a+1)) (v : κ → Word (b+1)) (z : ι → κ → ℂ) : Wave s :=
  ∑ i,∑ j,z i j • clusterTensorLift r (basisGuiding p u i) (basisGuiding p v j)

theorem full_complex_tensor_spans (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    {u : ι → Word (a+1)} {v : κ → Word (b+1)} (hu : Basis l d u) (hv : Basis l e v)
    (F : Wave s) (hsL : ∀ m w,Statistics l (clusterSliceWave r m w F))
    (hdL : ∀ m w,Degree d (clusterSliceWave r m w F))
    (hsR : ∀ m w,Statistics l (clusterSliceWave (flipClusterEquiv r) m w F))
    (hdR : ∀ m w,Degree e (clusterSliceWave (flipClusterEquiv r) m w F)) :
    ∃ z : ι → κ → ℂ,chartTensor r (l+1) u v z=F := by
  classical
  have hstats (i : ι) : Statistics l (leftCoefficientWave r u F i) := by
    intro j k hne z
    unfold leftCoefficientWave
    simp only [Pi.smul_apply,← C_mul',map_mul,rename_C,
      hsR (powersOf (u i)) (profile (u i)) j k hne z]
    ring
  have hdeg (i : ι) : Degree e (leftCoefficientWave r u F i) := by
    intro z
    unfold leftCoefficientWave
    simp only [Pi.smul_apply,← C_mul']
    simpa only [zero_add] using (isHomogeneous_C _ _).mul
      (hdR (powersOf (u i)) (profile (u i)) z)
  choose z hz using fun i=>complex_guiding_spans hv (hstats i) (hdeg i)
  refine ⟨z,?_⟩
  rw [left_cluster_reconstruct r hu F hsL hdL]
  unfold chartTensor
  refine Finset.sum_congr rfl fun i _=>?_
  rw [← hz i,complex_guiding_basis_sum]
  funext w
  simp only [Finset.sum_apply,Pi.smul_apply,clusterTensorLift,map_sum,map_smul,Finset.mul_sum,
    mul_smul_comm]

end
end FQHEResearch.StaticD05.ChartBinding
