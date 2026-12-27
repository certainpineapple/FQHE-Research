import FQHEResearch.ChargedB01TensorFiniteIntegral

namespace FQHEResearch
open JainSphereProjectionActual JainSphereChart
open scoped BigOperators

/-- Actual orthogonal product-basis inner product is zero for every
distinct pair of degree-D output tuples; no numerical Gram assumption. -/
theorem chargedB01OutputBasis_orthogonal {n : ℕ} (D : ℕ)
    (j l : Fin n→Fin (D+1)) (hne : j≠l) :
    chargedB01TensorIntegral n (fun x φ=>
      star (∏ i,hol (D-(j i).val) (j i).val (x i) (φ i))*
        (∏ i,hol (D-(l i).val) (l i).val (x i) (φ i)))=0 := by
  change chargedB01TensorIntegral n (fun x φ=>
      star (∏ i,chartMode (D-(j i).val) (j i).val (j i).val (x i) (φ i))*
        (∏ i,chartMode (D-(l i).val) (l i).val (l i).val (x i) (φ i)))=0
  rw [chargedB01TensorIntegral_overlap]
  have hex : ∃ i,j i≠l i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hex
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact hol_offdiag_actual _ _ _ _ (fun h=>hi (Fin.ext h))

/-- Literal normalization is the full product of the one-particle
sphere norms and is nonzero. -/
theorem chargedB01OutputBasis_norm_ne {n : ℕ} (D : ℕ)
    (j : Fin n→Fin (D+1)) :
    (∏ i,chartInner (hol (D-(j i).val) (j i).val)
      (hol (D-(j i).val) (j i).val))≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [hol_norm_actual]
  exact_mod_cast JainProjectionWeights.sphereNorm_ne (D-(j i).val) (j i).val

/-- Genuine many-particle orthogonal projection coefficient, computed
by the iterated normalized sphere integral, equals the sum of products
of actual normalized one-particle projected monomial amplitudes.
All off-diagonal input and output mode choices are allowed. -/
theorem chargedB01TensorProjection_integral {I : Type*} [Fintype I] {n : ℕ}
    (D : ℕ) (j : Fin n→Fin (D+1))
    (R S : I→Fin n→ℕ) (K : I→Fin n→ℤ) (c : I→ℂ) :
    chargedB01TensorIntegral n (fun x φ=>
      star (∏ i,hol (D-(j i).val) (j i).val (x i) (φ i))*
        (∑ a,c a*(∏ i,chartMode (R a i) (S a i) (K a i) (x i) (φ i)))) /
      (∏ i,chartInner (hol (D-(j i).val) (j i).val) (hol (D-(j i).val) (j i).val))=
      ∑ a,c a*(∏ i,projectedCoeff (D-(j i).val) (j i).val
        (chartMode (R a i) (S a i) (K a i))) := by
  change chargedB01TensorIntegral n (fun x φ=>
      star (∏ i,chartMode (D-(j i).val) (j i).val (j i).val (x i) (φ i))*
        (∑ a,c a*(∏ i,chartMode (R a i) (S a i) (K a i) (x i) (φ i)))) / _ = _
  rw [chargedB01TensorIntegral_finite,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [projectedCoeff,Finset.prod_div_distrib,←mul_div_assoc]
  rfl

end FQHEResearch
