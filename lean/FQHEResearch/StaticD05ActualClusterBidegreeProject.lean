import FQHEResearch.StaticD05ReverseClusterLocalSector

/-! Exact bidegree projection on actual guiding/cyclotron components.
Keep precisely the monomials with fixed right guiding-minus-bar
degree. This is a genuine coefficient filter, not a chosen basis or
an assumed joint-sector projection. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def clusterRightDegree (r : Fin a ⊕ Fin b ≃ Fin s) (m : Index s) : ℕ :=
  ∑ j,((clusterExponentEquiv r).symm m).2 j

def clusterDegreePart (r : Fin a ⊕ Fin b ≃ Fin s) (k : ℕ) (f : P s) : P s :=
  ∑ m ∈ f.support,if clusterRightDegree r m=k then monomial m (coeff m f) else 0

theorem cluster_degree_part_coeff (r : Fin a ⊕ Fin b ≃ Fin s) (k : ℕ)
    (f : P s) (m : Index s) :
    coeff m (clusterDegreePart r k f)=if clusterRightDegree r m=k then coeff m f else 0 := by
  classical
  unfold clusterDegreePart
  simp only [coeff_sum,apply_ite (coeff m),coeff_monomial,coeff_zero]
  rw [Finset.sum_eq_single m]
  · simp
  · intro u _ hu
    simp [hu,Ne.symm hu]
  · intro hm
    simp [not_mem_support_iff.mp hm]

theorem cluster_degree_part_grade (r : Fin a ⊕ Fin b ≃ Fin s) (k : ℕ)
    {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    (clusterDegreePart r k f).IsHomogeneous d := by
  intro m hm
  rw [cluster_degree_part_coeff] at hm
  split_ifs at hm
  · exact hf hm
  · exact (hm rfl).elim

def clusterDegreeProject (r : Fin a ⊕ Fin b ≃ Fin s) (e : ℕ) (F : Wave s) : Wave s :=
  fun z=>clusterDegreePart r (e+bars (z∘clusterRight r)) (F z)

theorem cluster_degree_project_slice (r : Fin a ⊕ Fin b ≃ Fin s) (e : ℕ)
    (F : Wave s) (v : Index b) (w : Pattern b) :
    clusterSliceWave r v w (clusterDegreeProject r e F) =
      if (∑ j,v j)=e+bars w then clusterSliceWave r v w F else 0 := by
  have hcoeff (u : Pattern a) (m : Index a) :
      coeff m (clusterSliceWave r v w (clusterDegreeProject r e F) u)=
      if (∑ j,v j)=e+bars w then coeff m (clusterSliceWave r v w F u) else 0 := by
    have hR : clusterPattern r u w ∘ clusterRight r=w := funext (clusterPattern_right r u w)
    have he : clusterRightDegree r (clusterExponent r m v)=∑ j,v j := by
      unfold clusterRightDegree
      change (∑ j,((clusterExponentEquiv r).symm ((clusterExponentEquiv r) (m,v))).2 j)=_
      rw [Equiv.symm_apply_apply]
    simp only [clusterSliceWave,clusterDegreeProject,cluster_right_slice_coeff,
      cluster_degree_part_coeff,hR,he]
  by_cases h : (∑ j,v j)=e+bars w
  · rw [if_pos h]
    funext u
    ext m
    have H := hcoeff u m
    rw [if_pos h] at H
    exact H
  · rw [if_neg h]
    funext u
    ext m
    change coeff m (clusterSliceWave r v w (clusterDegreeProject r e F) u)=coeff m (0:P a)
    rw [coeff_zero]
    have H := hcoeff u m
    rw [if_neg h] at H
    exact H


theorem cluster_degree_project_degree (r : Fin a ⊕ Fin b ≃ Fin s) (e d : ℕ)
    {F : Wave s} (hF : Degree d F) : Degree d (clusterDegreeProject r e F) := by
  intro z
  exact cluster_degree_part_grade r _ (hF z)

end
end FQHEResearch.StaticD05
