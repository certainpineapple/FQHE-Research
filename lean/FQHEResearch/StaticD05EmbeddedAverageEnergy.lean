import FQHEResearch.StaticD05EmbeddedSignedAverage
import FQHEResearch.StaticD05JointNorthParseval
import FQHEResearch.StaticD05OrderedContactAverage

/-! Physical energy contraction under the symmetry projection on
its own cluster, by exact spectator Parseval and the actual local
signed averages. No comparison of arbitrary individual permuted edges. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04
noncomputable section

theorem embedded_trimer_average_energy_le {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointNorthEnergy p r (embeddedSignedAverage r p F) ≤ jointNorthEnergy p r F := by
  let G := embeddedSignedAverage r p F
  let V := northRightSupport p r G ∪ northRightSupport p r F
  have hG : northRightSupport p r G ⊆ V := Finset.subset_union_left
  have hF : northRightSupport p r F ⊆ V := Finset.subset_union_right
  change jointNorthEnergy p r G ≤ _
  rw [joint_north_parseval_on hp r G V hG,joint_north_parseval_on hp r F V hF]
  apply Finset.sum_le_sum
  intro w hw
  apply Finset.sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (mass_pos v).le
  rw [show clusterSliceWave r v w G = signedWaveAverage p (clusterSliceWave r v w F)
    from embedded_signed_average_slice r p F v w]
  exact signed_average_trimer_le hp _

set_option linter.constructorNameAsVariable false in
theorem embedded_dimer_average_energy_le {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 2 ⊕ Fin 3 ≃ Fin 5) (F : Wave 5) :
    contact (clusterLeft r 0) (clusterLeft r 1) p (embeddedSignedAverage r p F) ≤
      contact (clusterLeft r 0) (clusterLeft r 1) p F := by
  let G := embeddedSignedAverage r p F
  let V := contactRightSupport r p 0 1 G ∪ contactRightSupport r p 0 1 F
  have hG : contactRightSupport r p 0 1 G ⊆ V := Finset.subset_union_left
  have hF : contactRightSupport r p 0 1 F ⊆ V := Finset.subset_union_right
  have hn : (0:Fin 2)≠1 := by decide
  change contact (clusterLeft r 0) (clusterLeft r 1) p G ≤ _
  rw [cluster_left_contact_parseval_on r hp hn G V hG,
    cluster_left_contact_parseval_on r hp hn F V hF]
  apply Finset.sum_le_sum
  intro w hw
  apply Finset.sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (mass_pos v).le
  rw [show clusterSliceWave r v w G = signedWaveAverage p (clusterSliceWave r v w F)
    from embedded_signed_average_slice r p F v w]
  exact signed_average_dimer_le hp _

end
end FQHEResearch.StaticD05
