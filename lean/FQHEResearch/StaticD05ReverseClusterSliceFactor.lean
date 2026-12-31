import FQHEResearch.StaticD05ReverseClusterCoefficientSlice

/-! Genuine factor and reverse reconstruction for disjoint-cluster
polynomials, as a finite coefficient identity. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_exponent_mapDomain (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) :
    Finsupp.mapDomain (clusterLeft r) u+Finsupp.mapDomain (clusterRight r) v=
      clusterExponent r u v := by
  have hL : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have hR : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  have hne (i : Fin a) (j : Fin b) : clusterLeft r i≠clusterRight r j :=
    fun h=>Sum.noConfusion (r.injective h)
  ext k
  obtain ⟨l,rfl⟩ := r.surjective k
  cases l with
  | inl i =>
    change (_ : Index s) (clusterLeft r i)=clusterExponent r u v (clusterLeft r i)
    have hz : Finsupp.mapDomain (clusterRight r) v (clusterLeft r i)=0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨j,h⟩
      exact hne i j h.symm
    simp only [Finsupp.add_apply,Finsupp.mapDomain_apply hL,hz,add_zero,clusterExponent_left]
  | inr j =>
    change (_ : Index s) (clusterRight r j)=clusterExponent r u v (clusterRight r j)
    have hz : Finsupp.mapDomain (clusterLeft r) u (clusterRight r j)=0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨i,h⟩
      exact hne i j h
    simp only [Finsupp.add_apply,Finsupp.mapDomain_apply hR,hz,zero_add,clusterExponent_right]

theorem cluster_monomial_factor (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) (c : ℂ) :
    rename (clusterLeft r) (monomial u c)*rename (clusterRight r) (monomial v 1)=
      monomial (clusterExponent r u v) c := by
  rw [rename_monomial,rename_monomial,monomial_mul,cluster_exponent_mapDomain,mul_one]

theorem cluster_right_slice_monomial (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v w : Index b) (c : ℂ) :
    clusterRightSlice r w (monomial (clusterExponent r u v) c)=
      if v=w then monomial u c else 0 := by
  ext t
  rw [cluster_right_slice_coeff]
  have he : clusterExponent r u v=clusterExponent r t w ↔ u=t ∧ v=w := by
    change (clusterExponentEquiv r (u,v)=clusterExponentEquiv r (t,w)) ↔ _
    rw [(clusterExponentEquiv r).injective.eq_iff,Prod.mk.injEq]
  by_cases hv : v=w
  · subst w
    simp [coeff_monomial,he]
  · simp [coeff_monomial,he,hv]

theorem cluster_right_slice_factor (r : Fin a ⊕ Fin b ≃ Fin s)
    (v w : Index b) (f : P a) :
    clusterRightSlice r w (rename (clusterLeft r) f*rename (clusterRight r) (monomial v 1))=
      if v=w then f else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,add_mul,cluster_right_slice_add,hf,hg]
    split_ifs <;> simp
  | monomial u c => rw [cluster_monomial_factor,cluster_right_slice_monomial]

theorem cluster_right_slice_sum (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b)
    {T : Type*} (S : Finset T) (f : T→P s) :
    clusterRightSlice r v (∑ t ∈ S,f t)=∑ t ∈ S,clusterRightSlice r v (f t) := by
  ext u
  simp only [cluster_right_slice_coeff,coeff_sum]

theorem cluster_right_slice_ext (r : Fin a ⊕ Fin b ≃ Fin s)
    {f g : P s} (h : ∀ v : Index b, clusterRightSlice r v f=clusterRightSlice r v g) :
    f=g := by
  ext m
  obtain ⟨uv,rfl⟩ := (clusterExponentEquiv r).surjective m
  have hc := congrArg (coeff uv.1) (h uv.2)
  simpa only [cluster_right_slice_coeff] using hc

end
end FQHEResearch.StaticD05
