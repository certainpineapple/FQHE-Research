import FQHEResearch.JainA06Graphs
import FQHEResearch.JainA02TargetClusterOrder

/-! Count the squared edges internal to each cluster before symmetrizing. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02RelativeOrderExact JainA02OffsetScaling JainA02DeltaRelativeMinimum

variable {n d : ℕ} (E : Edges n d)

def internal (T : Finset (Fin (n+1))) :=
  ∑ i, if (E i).1 ∈ T ∧ (E i).2 ∈ T then 2 else 0

theorem graph_clusters (a t : ℕ) (ht : ∀ T : Finset (Fin (n+1)), T.card = a → t ≤ internal E T) :
    Clusters (symmetricGraph E) a t := by
  intro S o hc _
  apply Submodule.sum_mem
  intro σ _
  let T := S.map σ.symm.toEmbedding
  have hm (i) (hi : i ∈ T) : σ i ∈ S := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa using hj
  have he : T.card = a := (Finset.card_map _).trans hc
  rw [relative_order_iff,order_iff_scale_dvd]
  apply dvd_trans (pow_dvd_pow (Polynomial.X : Polynomial (P n)) (ht T he))
  unfold internal graphTerm
  rw [← Finset.prod_pow_eq_pow_sum,map_prod,map_prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [map_pow,map_pow,map_sub,map_sub]
  split
  next hi =>
    apply pow_dvd_pow_of_dvd
    rw [centered_scaled_X,centered_scaled_X]
    simp only [collapseCluster,if_pos (hm _ hi.1),if_pos (hm _ hi.2),
      add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_right _ _
  next => simp

theorem indicator_card (T : Finset (Fin (n+1))) :
    (∑ i : Fin (n+1), if i ∈ T then 1 else 0) = T.card := by
  rw [← Finset.sum_filter]
  simp

set_option maxHeartbeats 600000 in
theorem U4_triples : Clusters U4 3 2 := by
  apply graph_clusters
  intro T hc
  have h := (indicator_card T).trans hc
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
  simp [internal,edgesFour,Fin.sum_univ_succ] at h ⊢
  split_ifs at h <;> simp_all

set_option maxHeartbeats 1200000 in
theorem five_counts (T : Finset (Fin 5)) :
    (T.card = 3 → 2 ≤ internal edgesFive T) ∧
    (T.card = 4 → 6 ≤ internal edgesFive T) := by
  rw [← indicator_card T]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [internal,edgesFive,Fin.sum_univ_succ]
  by_cases h0 : 0 ∈ T <;> by_cases h1 : 1 ∈ T <;> by_cases h2 : 2 ∈ T <;>
    by_cases h3 : 3 ∈ T <;> by_cases h4 : 4 ∈ T <;> simp [h0,h1,h2,h3,h4]

theorem U5_triples : Clusters U5 3 2 :=
  graph_clusters edgesFive 3 2 (fun T => (five_counts T).1)

theorem U5_quads : Clusters U5 4 6 :=
  graph_clusters edgesFive 4 6 (fun T => (five_counts T).2)

end FQHEResearch.JainA06
