import FQHEResearch.StaticD05BidegreeContactContraction
import FQHEResearch.StaticD05ReverseClusterLocalSector
import FQHEResearch.StaticD05ReverseClusterParseval

/-! The actual bidegree coefficient filter is norm-contractive,
complex-linear, and fixes the exact product lowest input of the
corresponding local degrees. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

def clusterDegreePartLinear (r : Fin a ⊕ Fin b ≃ Fin s) (k : ℕ) : P s→ₗ[ℂ] P s where
  toFun := clusterDegreePart r k
  map_add' f g := by
    ext m
    simp only [cluster_degree_part_coeff,coeff_add]
    split_ifs <;> simp
  map_smul' c f := by
    ext m
    simp only [cluster_degree_part_coeff,coeff_smul]
    split_ifs <;> simp

theorem cluster_degree_part_support (r : Fin a ⊕ Fin b ≃ Fin s) (k : ℕ) (f : P s) :
    (clusterDegreePart r k f).support⊆f.support := by
  intro m hm
  have h := mem_support_iff.mp hm
  rw [cluster_degree_part_coeff] at h
  split_ifs at h
  · exact mem_support_iff.mpr h
  · exact (h rfl).elim

theorem cluster_degree_part_norm_le (r : Fin a ⊕ Fin b ≃ Fin s) (k : ℕ) (f : P s) :
    ‖clusterDegreePart r k f‖≤‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [fischer_norm_on _ f.support (cluster_degree_part_support r k f),StaticD04.norm_eq f]
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (mass_pos m).le
  rw [cluster_degree_part_coeff]
  split_ifs
  · exact le_rfl
  · simp

theorem cluster_degree_project_fixed_product (r : Fin a ⊕ Fin b ≃ Fin s)
    {e : ℕ} {f : P a} {g : P b} (hg : g.IsHomogeneous e) {F : Wave s}
    (hF : F (fun _=>false)=rename (clusterLeft r) f*rename (clusterRight r) g) :
    clusterDegreeProject r e F (fun _=>false)=F (fun _=>false) := by
  apply cluster_right_slice_ext r
  intro v
  have H := congrFun (cluster_degree_project_slice r e F v (fun _=>false)) (fun _=>false)
  have hb : bars (fun _ : Fin b=>false)=0 := by simp [bars]
  rw [hb,add_zero] at H
  by_cases hv : (∑ j,v j)=e
  · rw [if_pos hv] at H
    change clusterRightSlice r v (clusterDegreeProject r e F
      (clusterPattern r (fun _=>false) (fun _=>false)))=
      clusterRightSlice r v (F (clusterPattern r (fun _=>false) (fun _=>false))) at H
    rwa [clusterPattern_false] at H
  · rw [if_neg hv] at H
    change clusterRightSlice r v (clusterDegreeProject r e F
      (clusterPattern r (fun _=>false) (fun _=>false)))=0 at H
    rw [clusterPattern_false] at H
    have hz : coeff v g=0 := by
      by_contra hn
      exact hv (grade_sum hg hn)
    rw [H,hF,cluster_right_slice_product,hz,zero_smul]

end
end FQHEResearch.StaticD05
