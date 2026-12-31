import FQHEResearch.StaticD04AllOrderSliceParseval
import FQHEResearch.StaticD05BidegreeContactContraction

/-! The genuine bidegree filter decreases both sets of internal
physical contacts, by exact spectator slice Parseval. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

theorem cluster_degree_project_left_all_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (e : ℕ) (F : Wave s) {p : ℕ}
    {i j : Fin a} (hne : i≠j) :
    contact (clusterLeft r i) (clusterLeft r j) p (clusterDegreeProject r e F) ≤
      contact (clusterLeft r i) (clusterLeft r j) p F := by
  let V := allContactRightSupport r p i j (clusterDegreeProject r e F) ∪ allContactRightSupport r p i j F
  rw [cluster_left_all_contact_parseval_on r hne _ V Finset.subset_union_left,
    cluster_left_all_contact_parseval_on r hne F V Finset.subset_union_right]
  refine Finset.sum_le_sum fun w _=>Finset.sum_le_sum fun v _=> ?_
  apply mul_le_mul_of_nonneg_left _ (mass_pos v).le
  rw [cluster_degree_project_slice]
  split_ifs
  · exact le_rfl
  · rw [contact_zero]
    exact contact_nonneg _ _ _

theorem cluster_degree_project_right_all_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F)
    {p : ℕ} {i j : Fin b} (hne : i≠j) :
    contact (clusterRight r i) (clusterRight r j) p (clusterDegreeProject r e F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  rw [cluster_degree_project_flip r hF]
  exact cluster_degree_project_left_all_contact_le (flipClusterEquiv r) d F hne

end
end FQHEResearch.StaticD05
