import FQHEResearch.JainPhysicalTensorProjection

open scoped BigOperators
namespace FQHEResearch.JainPhysicalProjectedPolynomial
open FQHEResearch.JainPhysicalTensorProjection
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading

abbrev Part (n : ℕ) := Fin n × Bool
abbrev Basis (n q : ℕ) := Part n → Fin (physicalFlux n q+1)

/-- The actual product-basis orthogonal projection polynomial:
every term is the product of the accepted single-particle
orthogonal projection amplitudes, with signed Slater expansion. -/
noncomputable def physicalTensorPolynomial (n q : ℕ) : MvPolynomial (Part n) ℂ :=
  ∑ m : Basis n q, MvPolynomial.monomial
    (exponentVector (fun i => (m i).val)) (tensorCoeff n q m)

theorem basisExponent_injective (n q : ℕ) :
    Function.Injective (fun m : Basis n q => exponentVector (fun i => (m i).val)) := by
  intro m m' h
  have he := Finsupp.equivFunOnFinite.symm.injective h
  funext i
  apply Fin.ext
  exact congrFun he i

/-- No ordinary projected monomial has an exponent outside the
actual final single-particle LLL flux range. -/
theorem unshifted_outside_zero (n q : ℕ) (hn : 2≤n)
    (d : Exponent n) (c : Part n) (h : physicalFlux n q < d c) :
    MvPolynomial.coeff d (unshiftedProjectedPolynomial n q (physicalM n q))=0 := by
  by_contra hd
  have he : exponentVector (fun i => d i)=d := by ext i; rfl
  have hh : MvPolynomial.coeff (exponentVector (fun i => d i+1))
      (shiftedProjectedPolynomial n q (physicalM n q))≠0 := by
    rw [coeff_shifted_unshifted,he]
    exact hd
  have hm := actual_coordinate_max n q (by omega) c _ hh
  change d c+1≤q*(2*n-1)+n-1 at hm
  unfold physicalFlux at h
  omega

/-- The full physical product-basis projected polynomial is
exactly the earlier actual real electronic polynomial, up to
the single common nonzero projection scalar (M_q+2)^(2n).
Not only selected coefficients: equality of whole polynomials. -/
theorem physical_projected_polynomial (n q : ℕ) (hn : 2≤n) :
    MvPolynomial.C ((((physicalFlux n q : ℝ)+2 : ℝ) : ℂ)^(2*n)) *
      physicalTensorPolynomial n q =
    MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial n q (physicalM n q)) := by
  classical
  ext d
  unfold physicalTensorPolynomial
  simp only [Finset.mul_sum,MvPolynomial.C_mul_monomial,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial,MvPolynomial.coeff_map]
  by_cases h : ∀ i,d i≤physicalFlux n q
  · let m : Basis n q := fun i => ⟨d i,by have hi:=h i; omega⟩
    have he : exponentVector (fun i => (m i).val)=d := by ext i; rfl
    rw [Finset.sum_eq_single m]
    · simp only [he,if_pos rfl]
      simpa only [he] using actual_tensor_coefficient n q hn m
    · intro m' _ hne
      have hne' : exponentVector (fun i => (m' i).val)≠d := by
        intro h'
        apply hne
        exact basisExponent_injective n q (h'.trans he.symm)
      simp [hne',Ne.symm hne']
    · intro hnot
      exact (hnot (Finset.mem_univ m)).elim
  · obtain ⟨c,hc⟩ := not_forall.mp h
    have hz := unshifted_outside_zero n q hn d c (Nat.lt_of_not_ge hc)
    rw [hz,map_zero]
    apply Finset.sum_eq_zero
    intro m _
    have hm : exponentVector (fun i => (m i).val)≠d := by
      intro he
      have hc' := congrArg (fun p : Exponent n => p c) he
      change (m c).val=d c at hc'
      have hi := (m c).isLt
      exact hc (by omega)
    simp [hm,Ne.symm hm]

theorem physical_projection_scalar_ne (n q : ℕ) :
    (((((physicalFlux n q : ℝ)+2 : ℝ) : ℂ)^(2*n)))≠0 := by
  apply pow_ne_zero
  exact_mod_cast (show ((physicalFlux n q:ℝ)+2)≠0 by positivity)

end FQHEResearch.JainPhysicalProjectedPolynomial
