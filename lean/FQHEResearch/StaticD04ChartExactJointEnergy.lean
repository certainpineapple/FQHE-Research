import FQHEResearch.StaticD04ChartJointLeftExactMatrix
import FQHEResearch.StaticD04ChartExactLocalMinimum

/-! Exact joint chart contact matrix on arbitrary complex tensor
coefficients. Both orthogonal spectator metrics are original
unnormalized occupation metrics. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def normalizedBasis (p : ℕ) (u : ι → Word s) (i : ι) : Wave s :=
  normalizedGuiding p u (fun j=>if j=i then 1 else 0)

theorem normalized_basis_gram {u : ι → Word s} (hu : Separated l u) (i j : ι) :
    complexWavePairing (normalizedBasis (l+1) u i) (normalizedBasis (l+1) u j) =
      if i=j then (metric (u i) 0:ℂ) else 0 := by
  unfold normalizedBasis
  rw [normalized_guiding_complex_pairing hu]
  by_cases he : i=j
  · subst j
    simp only [if_pos rfl]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro k _ hk; simp [hk]
  · rw [if_neg he]
    have hsum : ∑ k,metric (u k) 0*(if k=i then 1 else 0)*(if k=j then 1 else 0)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k=i
      · subst k; simp [he]
      · simp [hk]
    simp [hsum,he,Ne.symm he]

def normalizedJointChart (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (p : ℕ)
    (u : ι → Word (a+1)) (v : κ → Word (b+1)) (z : ι → κ → ℂ) : Wave s :=
  ∑ j,clusterTensorLift r (normalizedComplexGuiding p u (fun i=>z i j))
    (normalizedBasis p v j)

theorem normalized_complex_basis_sum (p : ℕ) (u : ι → Word (a+1)) (x : ι → ℂ) :
    normalizedComplexGuiding p u x=∑ i,x i • normalizedBasis p u i := by
  unfold normalizedComplexGuiding normalizedBasis normalizedGuiding
  rw [complex_guiding_basis_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  have he : basisGuiding p u i=guidingSigned p u (fun j=>if j=i then 1 else 0) := by
    funext w
    simp [basisGuiding,complexSignedGuiding,guidingSigned,guidingSuperpose,
      Fintype.sum_prod_type,assign,signed]
  rw [he,smul_comm]

theorem normalized_joint_flip (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (p : ℕ)
    (u : ι → Word (a+1)) (v : κ → Word (b+1)) (z : ι → κ → ℂ) :
    normalizedJointChart r p u v z =
      normalizedJointChart (flipClusterEquiv r) p v u (fun j i=>z i j) := by
  unfold normalizedJointChart
  funext w
  simp only [Finset.sum_apply,clusterTensorLift,normalized_complex_basis_sum,
    Pi.smul_apply,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  simp only [flip_cluster_left,flip_cluster_right,smul_mul_assoc,mul_smul_comm]
  rw [mul_comm]

def jointPhysicalEnergy (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (p : ℕ) (F : Wave s) : ℝ :=
  (∑ e : StaticD01.Pair (a+1),StaticD05.contact (clusterLeft r e.val.1) (clusterLeft r e.val.2) p F) +
  ∑ e : StaticD01.Pair (b+1),StaticD05.contact (clusterRight r e.val.1) (clusterRight r e.val.2) p F

theorem exact_joint_chart_energy {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℂ) :
    jointPhysicalEnergy r (l+1) (normalizedJointChart r (l+1) A.words B.words z) =
      StaticD04.ChartBinding.complexJointCost (Block.internal A.localBlock B.localBlock 0) z := by
  unfold jointPhysicalEnergy
  have hL (q : StaticD01.Pair (a+1)) :
      StaticD05.contact (clusterLeft r q.val.1) (clusterLeft r q.val.2) (l+1)
        (normalizedJointChart r (l+1) A.words B.words z) =
        ∑ j,metric (B.words j) 0*StaticD05.contact q.val.1 q.val.2 (l+1)
          (normalizedComplexGuiding (l+1) A.words (fun i=>z i j)) := by
    unfold normalizedJointChart
    exact joint_left_exact_matrix r (ne_of_lt q.property) _ _ _ _
      (normalized_basis_gram B.basis.separated)
  have hR (q : StaticD01.Pair (b+1)) :
      StaticD05.contact (clusterRight r q.val.1) (clusterRight r q.val.2) (l+1)
        (normalizedJointChart r (l+1) A.words B.words z) =
        ∑ i,metric (A.words i) 0*StaticD05.contact q.val.1 q.val.2 (l+1)
          (normalizedComplexGuiding (l+1) B.words (z i)) := by
    rw [normalized_joint_flip r]
    unfold normalizedJointChart
    exact joint_left_exact_matrix (flipClusterEquiv r) (ne_of_lt q.property) _ _ _ _
      (normalized_basis_gram A.basis.separated)
  simp only [hL,hR]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (StaticD01.Pair (a+1))))
    (t:=(Finset.univ : Finset κ)),
    Finset.sum_comm (s:=(Finset.univ : Finset (StaticD01.Pair (b+1))))
      (t:=(Finset.univ : Finset ι))]
  simp only [← Finset.mul_sum,exact_complex_signed_energy,
    StaticD04.ChartBinding.complexCost,StaticD04.ChartBinding.complexJointCost,
    Block.internal,joint,mul_add,Finset.sum_add_distrib]
  simp only [Sector.localBlock,StaticD03.Chart.orbitalBlock,StaticD03.Chart.block]
  ring

end
end FQHEResearch.StaticD05.ChartBinding
