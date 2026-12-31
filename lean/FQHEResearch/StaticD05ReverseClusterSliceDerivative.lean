import FQHEResearch.StaticD05ReverseClusterCoefficientSlice

/-! Exact derivative of an actual spectator coefficient slice.
No relative or degree restriction is required. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_exponent_single_left (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) (i : Fin a) :
    clusterExponent r u v + Finsupp.single (clusterLeft r i) 1 =
      clusterExponent r (u+Finsupp.single i 1) v := by
  ext k
  obtain ⟨l,rfl⟩ := r.surjective k
  cases l with
  | inl j =>
    change (clusterExponent r u v + Finsupp.single (clusterLeft r i) 1 : Index s)
      (clusterLeft r j)=clusterExponent r (u+Finsupp.single i 1) v (clusterLeft r j)
    simp only [Finsupp.add_apply,clusterExponent_left]
    have he : clusterLeft r i=clusterLeft r j ↔ i=j := by
      simp [clusterLeft,Function.comp_def]
    simp [Finsupp.single_apply,he]
  | inr j =>
    change (clusterExponent r u v + Finsupp.single (clusterLeft r i) 1 : Index s)
      (clusterRight r j)=clusterExponent r (u+Finsupp.single i 1) v (clusterRight r j)
    simp only [Finsupp.add_apply,clusterExponent_right]
    have he : clusterLeft r i≠clusterRight r j := by
      simp [clusterLeft,clusterRight,Function.comp_def]
    simp [Finsupp.single_apply,he,Ne.symm he]

theorem cluster_right_slice_pderiv (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Index b) (i : Fin a) (f : P s) :
    clusterRightSlice r v (pderiv (clusterLeft r i) f)=pderiv i (clusterRightSlice r v f) := by
  ext u
  rw [cluster_right_slice_coeff,derivative_coeff,derivative_coeff,
    cluster_right_slice_coeff,cluster_exponent_single_left,clusterExponent_left]

end
end FQHEResearch.StaticD05
