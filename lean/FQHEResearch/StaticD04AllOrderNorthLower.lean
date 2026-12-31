import FQHEResearch.StaticD04NearSemidefiniteFiber
import FQHEResearch.StaticD05JointNorthStrictExcited

/-! Actual north trimer energy bound on every scaled local lift,
including zero input and complex spectator coefficients. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD03 StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem trimer_lift_all_scaled_lower {p d : ℕ}
    {f : P 3} (c : ℂ) {F : Wave 3} (hF : F∈Lifts d (c • f)) :
    ‖c‖^2*trimer p d f ≤ ∑ k, tripleEdge p k F := by
  by_cases hc : c=0
  · subst c
    simp only [norm_zero,zero_pow (by decide : 2≠0),zero_mul]
    exact Finset.sum_nonneg fun k _ => contact_nonneg _ _ _
  · have hF' : F∈Lifts d (C c*f) := by simpa only [C_mul'] using hF
    have hs := scalar_lifts c⁻¹ hF'
    have hx : C c⁻¹*(C c*f)=f := by
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
    rw [hx] at hs
    have he : factorWave (C c⁻¹) F=c⁻¹ • F := by
      funext w
      simp [factorWave,C_mul']
    rw [he] at hs
    have hm : trimer p d f ≤ ∑ k,tripleEdge p k (c⁻¹ • F) :=
      minimum_le (fun _ _ => Finset.sum_nonneg fun _ _ => contact_nonneg _ _ _) hs
    have hh (k : Fin 3) :
        tripleEdge p k (c⁻¹ • F) = ‖c⁻¹‖^2*tripleEdge p k F :=
      all_contact_smul (edge_ne k) p F c⁻¹
    simp only [hh,← Finset.mul_sum,norm_inv,inv_pow] at hm
    have hn : ‖c‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
    have h := mul_le_mul_of_nonneg_left hm (sq_nonneg ‖c‖)
    rwa [← mul_assoc,mul_inv_cancel₀ hn,one_mul] at h

def allNorthRightSupport (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) : Finset (Index 2) :=
  Finset.univ.biUnion (fun k : Fin 3=>allContactRightSupport r p (edge k).1 (edge k).2 F)

theorem all_north_right_support_subset (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (F : Wave 5) (k : Fin 3) :
    allContactRightSupport r p (edge k).1 (edge k).2 F⊆allNorthRightSupport p r F :=
  fun _ h=>Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,h⟩

theorem joint_all_north_parseval_on {p : ℕ}
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) (V : Finset (Index 2))
    (hV : allNorthRightSupport p r F⊆V) :
    jointNorthEnergy p r F =
      ∑ w : Pattern 2, ∑ v ∈ V,mass v*∑ k,tripleEdge p k (clusterSliceWave r v w F) := by
  have H (k : Fin 3) := cluster_left_all_contact_parseval_on r (edge_ne k)
    F V ((all_north_right_support_subset p r F k).trans hV)
  unfold jointNorthEnergy
  simp only [H]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _=> ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _=> ?_
  simp only [tripleEdge,Finset.mul_sum]

theorem joint_north_slice_all_ground_lower {p : ℕ}
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r)) (v : Index 2) :
    ‖coeff v (normalizedDimer (p-1))‖^2 *
      trimer p (3*(p-1)) (normalizedTriple (p-1)) ≤
      ∑ k,tripleEdge p k (clusterSliceWave r v (fun _=>false) F.val.val) := by
  have hmem := actual_joint_north_slice F v (fun _=>false)
  exact trimer_lift_all_scaled_lower _
    ⟨joint_north_slice_lowest hF v,hmem.2⟩

theorem north_slice_all_ground_lower_on {p : ℕ}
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
      (joint_north_slice_all_ground_lower hF v) (mass_pos v).le

theorem joint_actual_all_north_lower {p : ℕ}
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r)) :
    (trimer p (3*(p-1)) (normalizedTriple (p-1)))≤jointNorthEnergy p r F.val.val := by
  let V := allNorthRightSupport p r F.val.val ∪ (normalizedDimer (p-1)).support
  rw [joint_all_north_parseval_on r F.val.val V Finset.subset_union_left]
  change (trimer p (3*(p-1)) (normalizedTriple (p-1)))≤∑ w : Pattern 2,northSliceEnergy F V w
  exact (north_slice_all_ground_lower_on hF V Finset.subset_union_right).trans
    (Finset.single_le_sum (fun w _=>north_slice_energy_nonneg F V w)
      (Finset.mem_univ (fun _=>false)))


end
end FQHEResearch.StaticD05
