import FQHEResearch.ChargedB02PowerQPModes

namespace FQHEResearch.PowerQP
open Polynomial JainSphereChart JainSphereProjectionActual

abbrev Expanded (I : Type*) (power q D : ℕ) :=
  (Fin (q+1)→I) × (chargedPowerCopies power (q+1) × (Fin (q+1)→Mode D))

noncomputable def expandedCoeff {I : Type*} {q : ℕ} (power D : ℕ)
    (U V W : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (b : Expanded I power q D) : ℂ :=
  T b.1*chargedPowerCopySign b.2.1 *
    ∏ i,amplitude D U V W (b.1 i) (chargedPowerInputExponent b.2.1 i) (b.2.2 i)

noncomputable def expandedInput {I : Type*} [Fintype I] {q : ℕ} (power D : ℕ)
    (U V W : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (x φ : Fin (q+1)→ℝ) : ℂ :=
  ∑ b : Expanded I power q D,expandedCoeff power D U V W T b*
    ∏ i,mode D (b.2.2 i) (x i) (φ i)

theorem expanded_projection {I : Type*} [Fintype I] {q : ℕ}
    (power D : ℕ) (U V W : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (j : Fin (q+1)→Fin (D+1)) :
    chargedB01TensorIntegral (q+1) (fun x φ=>
      star (∏ i,hol (D-(j i).val) (j i).val (x i) (φ i))*
        expandedInput power D U V W T x φ) /
        (∏ i,chartInner (hol (D-(j i).val) (j i).val)
          (hol (D-(j i).val) (j i).val)) =
      chargedPowerPhysicalTensorCoeff (power:=power) T (chargedQPPhysicalLabelCoeff D U V W) j := by
  classical
  unfold expandedInput
  simp_rw [←mode_exact]
  rw [chargedB01TensorProjection_integral]
  simp_rw [show ∀ (l : Mode D) (i : Fin (q+1)),
    projectedCoeff (D-(j i).val) (j i).val
      (chartMode (modeR D l) (modeS D l) (modeK D l)) =
      chargedQPQuadraticBasisCoeff D l.2.val l.1.val (j i) from by
        intro l i
        unfold chargedQPQuadraticBasisCoeff
        congr 1
        funext x φ
        exact mode_exact D l x φ]
  unfold chargedPowerPhysicalTensorCoeff
  simp only [labelCoeff_sum]
  simp_rw [Fintype.prod_sum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold expandedCoeff
  rw [Finset.prod_mul_distrib]
  ring

/-- Pointwise Slater sum in quadratic homogeneous spinors, multiplied by
the actual p-th power of the spherical Vandermonde. -/
noncomputable def sphereInput {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (U V W : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (x φ : Fin (q+1)→ℝ) : ℂ :=
  (∑ r,T r*∏ i,spinor m (U (r i)) (V (r i)) (W (r i)) (x i) (φ i)) *
    chargedB01SphereVandermonde q x φ^power

theorem expanded_literal {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (U V W : I→ℂ[X]) (hUVW : ∀ r,Bounds m (U r) (V r) (W r))
    (T : (Fin (q+1)→I)→ℂ) (x φ : Fin (q+1)→ℝ) :
    expandedInput power (power*q+m) U V W T x φ=
      sphereInput power m U V W T x φ := by
  classical
  unfold expandedInput sphereInput
  rw [chargedB01SphereVandermonde_power,Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  let c : ℂ := T r*chargedPowerCopySign π
  let a : Fin (q+1)→Mode (power*q+m)→ℂ := fun i l=>
    amplitude (power*q+m) U V W (r i) (chargedPowerInputExponent π i) l*
      mode (power*q+m) l (x i) (φ i)
  have he (l : Fin (q+1)→Mode (power*q+m)) :
      expandedCoeff power (power*q+m) U V W T (r,π,l)*
        (∏ i,mode (power*q+m) (l i) (x i) (φ i))=
      c*(∏ i,a i (l i)) := by
    unfold expandedCoeff c a
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [he,←Finset.mul_sum,←Fintype.prod_sum]
  have ha (i : Fin (q+1)) : (∑ l,a i l)=
      spinor m (U (r i)) (V (r i)) (W (r i)) (x i) (φ i)*
        hol (power*q-chargedPowerInputExponent π i) (chargedPowerInputExponent π i) (x i) (φ i) := by
    unfold a
    apply spinor_sum
    · exact chargedPowerInputExponent_bound π i
    · exact hUVW (r i)
  simp_rw [ha]
  rw [Finset.prod_mul_distrib]
  unfold c
  ring

/-- Orthogonal projection against a product LLL mode, with its
normalization given by the product of the single-particle norms. -/
noncomputable def integralCoeff {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (U V W : I→Polynomial ℂ) (T : (Fin (q+1)→I)→ℂ)
    (j : Fin (q+1)→Fin (power*q+m+1)) : ℂ :=
  chargedB01TensorIntegral (q+1) (fun x φ=>
    star (∏ i,hol (power*q+m-(j i).val) (j i).val (x i) (φ i))*
      sphereInput power m U V W T x φ) /
    ∏ i,chartInner (hol (power*q+m-(j i).val) (j i).val)
      (hol (power*q+m-(j i).val) (j i).val)

theorem integralCoeff_eq {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (U V W : I→Polynomial ℂ) (hUVW : ∀ r,Bounds m (U r) (V r) (W r))
    (T : (Fin (q+1)→I)→ℂ) (j : Fin (q+1)→Fin (power*q+m+1)) :
    integralCoeff power m U V W T j =
      chargedPowerPhysicalTensorCoeff (power:=power) T
        (chargedQPPhysicalLabelCoeff (power*q+m) U V W) j := by
  unfold integralCoeff
  simp_rw [←expanded_literal power m U V W hUVW]
  exact expanded_projection _ _ _ _ _ _ _


noncomputable def actualProjection {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (U V W : I → ℂ[X]) (T : (Fin (q+1)→I)→ℂ) :
    MvPolynomial (Fin (q+1)) ℂ :=
  ∑ j : Fin (q+1) → Fin (power*q+m+1), MvPolynomial.monomial
    (chargedExponentVector (fun i=>(j i).val)) (integralCoeff power m U V W T j)

theorem actualProjection_eq {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (U V W : I → ℂ[X]) (hUVW : ∀ r, Bounds m (U r) (V r) (W r))
    (T : (Fin (q+1)→I)→ℂ) :
    actualProjection power m U V W T =
      chargedPowerPhysicalTensorPolynomial (power:=power) T
        (chargedQPPhysicalLabelCoeff (power*q+m) U V W) := by
  unfold actualProjection chargedPowerPhysicalTensorPolynomial
  simp_rw [integralCoeff_eq power m U V W hUVW]

end FQHEResearch.PowerQP
