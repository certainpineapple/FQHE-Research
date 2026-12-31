import FQHEResearch.StaticD05ReverseClusterCoefficientSlice

/-! Exact Parseval for the genuine coefficient slices of every
polynomial. The sets may include extra zero coordinates, allowing a
single finite spectator index set for all cyclotron patterns. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

def clusterRightSupport (r : Fin a ⊕ Fin b ≃ Fin s) (f : P s) : Finset (Index b) :=
  f.support.image (fun m => ((clusterExponentEquiv r).symm m).2)

theorem fischer_norm_on {q : ℕ} (f : P q) (S : Finset (Index q))
    (hS : f.support ⊆ S) : ‖f‖^2=∑ m ∈ S,mass m*‖coeff m f‖^2 := by
  rw [norm_eq]
  refine Finset.sum_subset hS fun m _ hm => ?_
  simp [not_mem_support_iff.mp hm]

theorem cluster_right_slice_support (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b)
    (f : P s) : (clusterRightSlice r v f).support ⊆ clusterLeftSupport r f := by
  intro u hu
  have h := mem_support_iff.mp hu
  rw [cluster_right_slice_coeff] at h
  unfold clusterLeftSupport
  refine Finset.mem_image.mpr ⟨clusterExponent r u v,mem_support_iff.mpr h,?_⟩
  change ((clusterExponentEquiv r).symm ((clusterExponentEquiv r) (u,v))).1=u
  rw [Equiv.symm_apply_apply]

theorem cluster_right_slice_parseval_on (r : Fin a ⊕ Fin b ≃ Fin s)
    (f : P s) (U : Finset (Index a)) (V : Finset (Index b))
    (hU : clusterLeftSupport r f ⊆ U) (hV : clusterRightSupport r f ⊆ V) :
    ‖f‖^2 = ∑ v ∈ V,mass v*‖clusterRightSlice r v f‖^2 := by
  let e := clusterExponentEquiv r
  have hs : f.support ⊆ (U.product V).map e.toEmbedding := by
    intro m hm
    apply Finset.mem_map.mpr
    refine ⟨e.symm m,Finset.mem_product.mpr ⟨?_,?_⟩,e.apply_symm_apply m⟩
    · exact hU (Finset.mem_image.mpr ⟨m,hm,rfl⟩)
    · exact hV (Finset.mem_image.mpr ⟨m,hm,rfl⟩)
  rw [fischer_norm_on f _ hs,Finset.sum_map]
  change (∑ uv ∈ U ×ˢ V,mass (clusterExponent r uv.1 uv.2)*
    ‖coeff (clusterExponent r uv.1 uv.2) f‖^2)=_
  rw [Finset.sum_product]
  simp only [cluster_exponent_mass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [fischer_norm_on _ U ((cluster_right_slice_support r v f).trans hU),Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cluster_right_slice_coeff]
  ring

theorem cluster_right_slice_parseval (r : Fin a ⊕ Fin b ≃ Fin s) (f : P s) :
    ‖f‖^2=∑ v ∈ clusterRightSupport r f,mass v*‖clusterRightSlice r v f‖^2 :=
  cluster_right_slice_parseval_on r f _ _ (fun _ h=>h) (fun _ h=>h)

end
end FQHEResearch.StaticD05
