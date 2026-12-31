import FQHEResearch.StaticD05ActualClusterBidegreeProject
import FQHEResearch.StaticD05ActualJointSliceSpace
import FQHEResearch.StaticD05ReverseClusterContactParseval
import FQHEResearch.StaticD05PairZero

/-! The genuine bidegree filter decreases both sets of internal
physical contacts, by exact spectator slice Parseval. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

theorem cluster_degree_project_left_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    (e : ℕ) (F : Wave s) {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin a} (hne : i≠j) :
    contact (clusterLeft r i) (clusterLeft r j) p (clusterDegreeProject r e F) ≤
      contact (clusterLeft r i) (clusterLeft r j) p F := by
  let V := contactRightSupport r p i j (clusterDegreeProject r e F) ∪ contactRightSupport r p i j F
  rw [cluster_left_contact_parseval_on r hp hne _ V Finset.subset_union_left,
    cluster_left_contact_parseval_on r hp hne F V Finset.subset_union_right]
  refine Finset.sum_le_sum fun w _=>Finset.sum_le_sum fun v _=> ?_
  apply mul_le_mul_of_nonneg_left _ (mass_pos v).le
  rw [cluster_degree_project_slice]
  split_ifs
  · exact le_rfl
  · rw [contact_zero]
    exact contact_nonneg _ _ _

theorem cluster_degree_split (r : Fin a ⊕ Fin b ≃ Fin s) (m : Index s) :
    clusterRightDegree (flipClusterEquiv r) m+clusterRightDegree r m=∑ k,m k := by
  let e := clusterExponentEquiv r
  have he := cluster_exponent_grade r (e.symm m).1 (e.symm m).2
  change (∑ k,e (e.symm m) k)=(∑ i,(e.symm m).1 i)+(∑ j,(e.symm m).2 j) at he
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

theorem cluster_degree_project_flip (r : Fin a ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F) :
    clusterDegreeProject r e F=clusterDegreeProject (flipClusterEquiv r) d F := by
  funext z
  ext m
  simp only [clusterDegreeProject,cluster_degree_part_coeff]
  have hr : clusterRight (flipClusterEquiv r)=clusterLeft r := rfl
  rw [hr]
  by_cases h : coeff m (F z)=0
  · simp [h]
  · have hdeg := grade_sum (hF z) h
    have hsplit := cluster_degree_split r m
    have hbars := bars_cluster_split r z
    have he : clusterRightDegree r m=e+bars (z∘clusterRight r) ↔
        clusterRightDegree (flipClusterEquiv r) m=d+bars (z∘clusterLeft r) := by
      omega
    simp only [he]

theorem cluster_degree_project_right_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {F : Wave s} (hF : Degree (d+e) F)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin b} (hne : i≠j) :
    contact (clusterRight r i) (clusterRight r j) p (clusterDegreeProject r e F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  rw [cluster_degree_project_flip r hF]
  exact cluster_degree_project_left_contact_le (flipClusterEquiv r) d F hp hne

end
end FQHEResearch.StaticD05
