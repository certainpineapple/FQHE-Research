import FQHEResearch.ChargedB01ActualTensorIntegralBinding
import FQHEResearch.ChargedB01PowerActualTensor

namespace FQHEResearch
open Polynomial JainSpherePhysicalRows JainSphereProjectionActual JainSphereChart
open Equiv Equiv.Perm
open scoped BigOperators

/-- The exact finite mode labels in the expanded physical input:
arbitrary Slater tensor row assignment, p Vandermonde permutations,
and one single-conjugate homogeneous monomial per particle. -/
abbrev chargedB01PowerExpandedLabel (I : Type*) (power q D : ℕ) :=
  (Fin (q+1)→I) × (chargedPowerCopies power (q+1) × (Fin (q+1)→chargedB01InputLabel D))

noncomputable def chargedB01PowerExpandedCoeff {I : Type*} {q : ℕ} (power D : ℕ)
    (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (b : chargedB01PowerExpandedLabel I power q D) : ℂ :=
  T b.1*chargedPowerCopySign b.2.1 *
    ∏ i,chargedB01InputWeight D f g (b.1 i) (chargedPowerInputExponent b.2.1 i) (b.2.2 i)

/-- Literal expanded many-particle chart integrand. No restricted
determinant hypothesis: a true alternating input T is an allowed case.
The mode expansion multiplies Jastrow and spinor polynomials before
projection, with the entire degree-(D+1) monomial coefficient retained. -/
noncomputable def chargedB01PowerExpandedInput {I : Type*} [Fintype I] {q : ℕ} (power D : ℕ)
    (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (x φ : Fin (q+1)→ℝ) : ℂ :=
  ∑ b : chargedB01PowerExpandedLabel I power q D,chargedB01PowerExpandedCoeff power D f g T b*
    ∏ i,rowInput D (b.2.2 i).2.val (b.2.2 i).1 (x i) (φ i)

/-- Actual many-particle normalized orthogonal projection coefficient
from the independent sphere integral equals the exact coefficient
tensor already used in B01. -/
theorem chargedB01PowerExpandedInput_projection {I : Type*} [Fintype I] {q : ℕ}
    (power D : ℕ) (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (j : Fin (q+1)→Fin (D+1)) :
    chargedB01TensorIntegral (q+1) (fun x φ=>
      star (∏ i,hol (D-(j i).val) (j i).val (x i) (φ i))*
        chargedB01PowerExpandedInput power D f g T x φ) /
        (∏ i,chartInner (hol (D-(j i).val) (j i).val)
          (hol (D-(j i).val) (j i).val)) =
      chargedPowerPhysicalTensorCoeff (power:=power) T (chargedB01PhysicalLabelCoeff D f g) j := by
  classical
  unfold chargedB01PowerExpandedInput
  simp_rw [←chargedB01InputMode_exact]
  rw [chargedB01TensorProjection_integral]
  simp_rw [show ∀ (l : chargedB01InputLabel D) (i : Fin (q+1)),
    projectedCoeff (D-(j i).val) (j i).val
      (chartMode (chargedB01InputModeR D l) (chargedB01InputModeS D l) (chargedB01InputModeK D l)) =
      basisProjectionCoeff D l.2.val l.1 (j i) from by
        intro l i
        unfold basisProjectionCoeff
        congr 1
        funext x φ
        exact chargedB01InputMode_exact D l x φ]
  unfold chargedPowerPhysicalTensorCoeff
  simp only [chargedB01PhysicalLabelCoeff_sum]
  simp_rw [Fintype.prod_sum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold chargedB01PowerExpandedCoeff
  rw [Finset.prod_mul_distrib]
  ring

end FQHEResearch
