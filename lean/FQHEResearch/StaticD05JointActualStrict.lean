import FQHEResearch.StaticD05ActualJointSliceSpace
import FQHEResearch.StaticD05ReverseClusterContactParseval
import FQHEResearch.StaticD05ActualTrimerStatStrict

/-! Exact actual joint-sector north energy is strictly positive on
every nonzero common wave, by genuine spectator coefficient slices.
This supplies coercivity after finite dimension and continuity. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

theorem zero_cluster_contact_slice (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin a} (hne : i≠j)
    {F : Wave s} (hz : contact (clusterLeft r i) (clusterLeft r j) p F=0)
    (v : Index b) (w : Pattern b) :
    contact i j p (clusterSliceWave r v w F)=0 := by
  let V := insert v (contactRightSupport r p i j F)
  rw [cluster_left_contact_parseval_on r hp hne F V (Finset.subset_insert _ _)] at hz
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
    Finset.sum_nonneg fun u _=>mul_nonneg (mass_pos u).le
      (contact_nonneg i j (clusterSliceWave r u w F)))).mp hz w (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
    mul_nonneg (mass_pos u).le (contact_nonneg i j (clusterSliceWave r u w F)))).mp h₁
    v (Finset.mem_insert_self _ _)
  exact (mul_eq_zero.mp h₂).resolve_left (mass_pos v).ne'

def jointNorthEnergy (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) : ℝ :=
  ∑ k : Fin 3,contact (clusterLeft r (edge k).1) (clusterLeft r (edge k).2) p F

def jointSouthEnergy (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) : ℝ :=
  contact (clusterRight r 0) (clusterRight r 1) p F

def jointActualEnergy (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : actualJointSpace p r) : ℝ :=
  jointNorthEnergy p r F.val.val+jointSouthEnergy p r F.val.val

theorem joint_north_nonneg (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    0≤jointNorthEnergy p r F :=
  Finset.sum_nonneg fun k _=>contact_nonneg _ _ _

theorem joint_north_kernel_zero {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} (F : actualJointSpace p r)
    (hz : jointNorthEnergy p r F.val.val=0) : F=0 := by
  have he : ∀ k : Fin 3,contact (clusterLeft r (edge k).1)
      (clusterLeft r (edge k).2) p F.val.val=0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _=>contact_nonneg (clusterLeft r (edge k).1)
        (clusterLeft r (edge k).2) F.val.val)).mp hz k (Finset.mem_univ _)
  have hslice (v : Index 2) (w : Pattern 2) : clusterSliceWave r v w F.val.val=0 := by
    have hmem := actual_joint_north_slice F v w
    apply actual_trimer_kernel_zero hp (actual_local_stats hmem) (actual_local_degree hmem)
    unfold tripleEdge
    exact Finset.sum_eq_zero fun k _=>zero_cluster_contact_slice r hp (edge_ne k) (he k) v w
  apply Subtype.ext
  apply Subtype.ext
  funext b
  apply cluster_right_slice_ext r
  intro v
  have hb : clusterPattern r (b∘clusterLeft r) (b∘clusterRight r)=b := by
    apply cluster_pattern_ext r
    · funext i; exact clusterPattern_left r _ _ i
    · funext j; exact clusterPattern_right r _ _ j
  have H := congrFun (hslice v (b∘clusterRight r)) (b∘clusterLeft r)
  change clusterRightSlice r v (F.val.val (clusterPattern r
    (b∘clusterLeft r) (b∘clusterRight r)))=0 at H
  rw [hb] at H
  change clusterRightSlice r v (F.val.val b)=clusterRightSlice r v 0
  rw [H]
  ext u
  simp only [cluster_right_slice_coeff,coeff_zero]

theorem joint_actual_strict {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} (F : actualJointSpace p r)
    (hF : F≠0) : 0<jointActualEnergy p r F := by
  have hN : 0<jointNorthEnergy p r F.val.val := by
    apply lt_of_le_of_ne (joint_north_nonneg p r F.val.val)
    exact fun h=>hF (joint_north_kernel_zero hp F h.symm)
  exact add_pos_of_pos_of_nonneg hN (contact_nonneg _ _ _)

end
end FQHEResearch.StaticD05
