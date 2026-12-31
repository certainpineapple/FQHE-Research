import FQHEResearch.StaticD05JointNorthParseval

/-! Actual north lower bound, strict whenever an excited spectator
pattern has a nonzero genuine local slice in the concrete sector. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def northSliceEnergy {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} (F : actualJointSpace p r)
    (V : Finset (Index 2)) (w : Pattern 2) : ℝ :=
  ∑ v ∈ V,mass v*∑ k,tripleEdge p k (clusterSliceWave r v w F.val.val)

theorem north_slice_energy_nonneg {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5}
    (F : actualJointSpace p r) (V : Finset (Index 2)) (w : Pattern 2) :
    0≤northSliceEnergy F V w := by
  unfold northSliceEnergy
  exact Finset.sum_nonneg fun v _=>mul_nonneg (mass_pos v).le
    (Finset.sum_nonneg fun k _=>contact_nonneg _ _ _)

theorem north_slice_ground_lower_on {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r))
    (V : Finset (Index 2)) (hV : (normalizedDimer (p-1)).support⊆V) :
    (trimer p (3*(p-1)) (normalizedTriple (p-1)))≤northSliceEnergy F V (fun _=>false) := by
  have H := fischer_norm_on (normalizedDimer (p-1)) V hV
  rw [normalized_dimer_norm,one_pow] at H
  calc
    _ = (∑ v ∈ V,mass v*‖coeff v (normalizedDimer (p-1))‖^2)*(trimer p (3*(p-1)) (normalizedTriple (p-1))) := by
      rw [← H,one_mul]
    _ = ∑ v ∈ V,mass v*(‖coeff v (normalizedDimer (p-1))‖^2*(trimer p (3*(p-1)) (normalizedTriple (p-1)))) := by
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left
      (joint_north_slice_ground_lower hp hF v) (mass_pos v).le

theorem joint_actual_north_lower {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r)) :
    (trimer p (3*(p-1)) (normalizedTriple (p-1)))≤jointNorthEnergy p r F.val.val := by
  let V := northRightSupport p r F.val.val ∪ (normalizedDimer (p-1)).support
  rw [joint_north_parseval_on hp r F.val.val V Finset.subset_union_left]
  change (trimer p (3*(p-1)) (normalizedTriple (p-1)))≤∑ w : Pattern 2,northSliceEnergy F V w
  exact (north_slice_ground_lower_on hp hF V Finset.subset_union_right).trans
    (Finset.single_le_sum (fun w _=>north_slice_energy_nonneg F V w)
      (Finset.mem_univ (fun _=>false)))

theorem joint_actual_north_strict_excited {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r))
    (v : Index 2) (w : Pattern 2) (hw : w≠(fun _=>false))
    (hneq : clusterSliceWave r v w F.val.val≠0) :
    (trimer p (3*(p-1)) (normalizedTriple (p-1)))<jointNorthEnergy p r F.val.val := by
  let V := insert v (northRightSupport p r F.val.val ∪ (normalizedDimer (p-1)).support)
  have hv : v∈V := Finset.mem_insert_self _ _
  rw [joint_north_parseval_on hp r F.val.val V
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))]
  change (trimer p (3*(p-1)) (normalizedTriple (p-1)))<∑ w : Pattern 2,northSliceEnergy F V w
  have hg := north_slice_ground_lower_on hp hF V
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  have hW : 0<northSliceEnergy F V w := by
    have hmem := actual_joint_north_slice F v w
    have hpos := actual_trimer_stat_strict hp (actual_local_stats hmem)
      (actual_local_degree hmem) hneq
    unfold northSliceEnergy
    exact Finset.sum_pos' (fun u _=>mul_nonneg (mass_pos u).le
      (Finset.sum_nonneg fun k _=>contact_nonneg _ _ _))
      ⟨v,hv,mul_pos (mass_pos v) hpos⟩
  rw [← Finset.add_sum_erase Finset.univ (fun w=>northSliceEnergy F V w)
    (Finset.mem_univ (fun _=>false))]
  have H : 0<∑ t ∈ (Finset.univ : Finset (Pattern 2)).erase (fun _=>false),
      northSliceEnergy F V t :=
    Finset.sum_pos' (fun t _=>north_slice_energy_nonneg F V t)
      ⟨w,Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩,hW⟩
  linarith

end
end FQHEResearch.StaticD05
