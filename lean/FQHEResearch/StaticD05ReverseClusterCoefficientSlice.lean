import FQHEResearch.StaticD05ReverseClusterExponents

/-! Genuine spectator-monomial coefficient extraction for arbitrary
polynomials on disjoint clusters. Finite support only; no assumed
tensor decomposition or fixed polynomial degree. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def clusterLeftSupport (r : Fin a ⊕ Fin b ≃ Fin s) (f : P s) : Finset (Index a) :=
  f.support.image (fun m => ((clusterExponentEquiv r).symm m).1)

def clusterRightSlice (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b) (f : P s) : P a :=
  ∑ u ∈ clusterLeftSupport r f,monomial u (coeff (clusterExponent r u v) f)

theorem cluster_right_slice_coeff (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b)
    (f : P s) (u : Index a) :
    coeff u (clusterRightSlice r v f)=coeff (clusterExponent r u v) f := by
  classical
  unfold clusterRightSlice
  simp only [coeff_sum,coeff_monomial]
  rw [Finset.sum_eq_single u]
  · simp
  · intro m _ hm
    simp [hm,Ne.symm hm]
  · intro hu
    have hz : coeff (clusterExponent r u v) f=0 := by
      by_contra h
      apply hu
      unfold clusterLeftSupport
      refine Finset.mem_image.mpr ⟨clusterExponent r u v,mem_support_iff.mpr h,?_⟩
      change ((clusterExponentEquiv r).symm ((clusterExponentEquiv r) (u,v))).1=u
      rw [Equiv.symm_apply_apply]
    simp [hz]

theorem cluster_right_slice_add (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b) (f g : P s) :
    clusterRightSlice r v (f+g)=clusterRightSlice r v f+clusterRightSlice r v g := by
  ext u
  simp only [cluster_right_slice_coeff,coeff_add]

theorem cluster_right_slice_smul (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b) (c : ℂ) (f : P s) :
    clusterRightSlice r v (c • f)=c • clusterRightSlice r v f := by
  ext u
  simp only [cluster_right_slice_coeff,coeff_smul]

theorem cluster_right_slice_grade (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b)
    {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    (clusterRightSlice r v f).IsHomogeneous (d-∑ j,v j) := by
  intro u hu
  rw [cluster_right_slice_coeff] at hu
  have he := grade_sum hf hu
  rw [cluster_exponent_grade] at he
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simpa using (show (∑ i,u i)=d-∑ j,v j by omega)

end
end FQHEResearch.StaticD05
