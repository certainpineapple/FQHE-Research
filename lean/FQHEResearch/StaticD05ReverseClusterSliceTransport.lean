import FQHEResearch.StaticD05ReverseClusterSliceFactor
import FQHEResearch.StaticD05ReverseClusterParseval

/-! Exact finite reconstruction and local ring-map transport for every
physical polynomial and actual spectator slice. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_right_slice_zero_of_not_mem (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Index b) (f : P s) (hv : v∉clusterRightSupport r f) :
    clusterRightSlice r v f=0 := by
  ext u
  rw [cluster_right_slice_coeff,coeff_zero]
  by_contra hu
  apply hv
  unfold clusterRightSupport
  refine Finset.mem_image.mpr ⟨clusterExponent r u v,mem_support_iff.mpr hu,?_⟩
  change ((clusterExponentEquiv r).symm ((clusterExponentEquiv r) (u,v))).2=v
  rw [Equiv.symm_apply_apply]

theorem cluster_right_slice_reconstruction (r : Fin a ⊕ Fin b ≃ Fin s)
    (f : P s) :
    f=∑ v ∈ clusterRightSupport r f,
      rename (clusterLeft r) (clusterRightSlice r v f)*
      rename (clusterRight r) (monomial v 1) := by
  apply cluster_right_slice_ext r
  intro w
  rw [cluster_right_slice_sum]
  simp only [cluster_right_slice_factor]
  by_cases hw : w∈clusterRightSupport r f
  · rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hv
      simp [hv]
    · exact fun hn=> (hn hw).elim
  · rw [cluster_right_slice_zero_of_not_mem r w f hw]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have hne : v≠w := fun he=>hw (he ▸ hv)
    simp [hne]

theorem cluster_right_slice_transport (r : Fin a ⊕ Fin b ≃ Fin s)
    (R : P s→+*P s) (L : P a→+*P a)
    (hL : ∀ g : P a,R (rename (clusterLeft r) g)=rename (clusterLeft r) (L g))
    (hR : ∀ g : P b,R (rename (clusterRight r) g)=rename (clusterRight r) g)
    (v : Index b) (f : P s) :
    clusterRightSlice r v (R f)=L (clusterRightSlice r v f) := by
  conv_lhs => rw [cluster_right_slice_reconstruction r f]
  simp only [map_sum,map_mul,hL,hR,cluster_right_slice_sum,cluster_right_slice_factor]
  by_cases hv : v∈clusterRightSupport r f
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; simp [hw]
    · exact fun hn=> (hn hv).elim
  · rw [cluster_right_slice_zero_of_not_mem r v f hv,map_zero]
    apply Finset.sum_eq_zero
    intro w hw
    have hne : w≠v := fun he=>hv (he ▸ hw)
    simp [hne]

end
end FQHEResearch.StaticD05
