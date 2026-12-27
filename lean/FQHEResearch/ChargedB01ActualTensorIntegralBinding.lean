import FQHEResearch.ChargedB01TensorProjectionIntegral
import FQHEResearch.ChargedB01ActualTensor

namespace FQHEResearch
open Polynomial JainSpherePhysicalRows JainSphereProjectionActual JainSphereChart
open Equiv Equiv.Perm
open scoped BigOperators

abbrev chargedB01InputLabel (D : ℕ) := Bool × Fin (D+2)

noncomputable def chargedB01InputWeight {I : Type*} (D : ℕ)
    (f g : I→ℂ[X]) (r : I) (k : ℕ) (l : chargedB01InputLabel D) : ℂ :=
  (if l.1 then f r*X^k else g r*X^k).coeff l.2.val

def chargedB01InputModeR (D : ℕ) (l : chargedB01InputLabel D) : ℕ :=
  if l.1 then 1+(D+1-l.2.val) else D+1-l.2.val

def chargedB01InputModeS (D : ℕ) (l : chargedB01InputLabel D) : ℕ :=
  if l.1 then l.2.val else 1+l.2.val

def chargedB01InputModeK (D : ℕ) (l : chargedB01InputLabel D) : ℤ :=
  if l.1 then l.2.val else (l.2.val:ℤ)-1

theorem chargedB01InputMode_exact (D : ℕ) (l : chargedB01InputLabel D) (x φ : ℝ) :
    chartMode (chargedB01InputModeR D l) (chargedB01InputModeS D l) (chargedB01InputModeK D l) x φ =
      rowInput D l.2.val l.1 x φ := by
  rcases l with ⟨b,k⟩
  cases b
  · simp only [chargedB01InputModeR,chargedB01InputModeS,chargedB01InputModeK,rowInput,Bool.false_eq_true,if_false]
    exact (anti_v (D+1-k.val) k.val x φ).symm
  · simp only [chargedB01InputModeR,chargedB01InputModeS,chargedB01InputModeK,rowInput,if_pos rfl,if_true]
    exact (anti_u (D+1-k.val) k.val x φ).symm

theorem chargedB01PhysicalLabelCoeff_sum {I : Type*} (D : ℕ)
    (f g : I→ℂ[X]) (r : I) (k : ℕ) (j : Fin (D+1)) :
    chargedB01PhysicalLabelCoeff D f g r k j =
      ∑ l : chargedB01InputLabel D,chargedB01InputWeight D f g r k l*
        basisProjectionCoeff D l.2.val l.1 j := by
  unfold chargedB01PhysicalLabelCoeff chargedB01LinearCoeff
  rw [Fintype.sum_prod_type]
  simp [chargedB01InputWeight,add_comm]

/-- The exact finite mode labels in the expanded physical input:
arbitrary Slater tensor row assignment, two Vandermonde permutations,
and one single-conjugate homogeneous monomial per particle. -/
abbrev chargedB01ExpandedLabel (I : Type*) (q D : ℕ) :=
  (Fin (q+1)→I) × (Equiv.Perm (Fin (q+1)) ×
    (Equiv.Perm (Fin (q+1)) × (Fin (q+1)→chargedB01InputLabel D)))

noncomputable def chargedB01ExpandedCoeff {I : Type*} {q : ℕ} (D : ℕ)
    (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (b : chargedB01ExpandedLabel I q D) : ℂ :=
  T b.1*(((sign b.2.1 : ℤ):ℂ)*((sign b.2.2.1 : ℤ):ℂ)) *
    ∏ i,chargedB01InputWeight D f g (b.1 i) (chargedInputExponent b.2.1 b.2.2.1 i) (b.2.2.2 i)

/-- Literal expanded many-particle chart integrand. No restricted
determinant hypothesis: a true alternating input T is an allowed case.
The mode expansion multiplies Jastrow and spinor polynomials before
projection, with the entire degree-(D+1) monomial coefficient retained. -/
noncomputable def chargedB01ExpandedInput {I : Type*} [Fintype I] {q : ℕ} (D : ℕ)
    (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (x φ : Fin (q+1)→ℝ) : ℂ :=
  ∑ b : chargedB01ExpandedLabel I q D,chargedB01ExpandedCoeff D f g T b*
    ∏ i,rowInput D (b.2.2.2 i).2.val (b.2.2.2 i).1 (x i) (φ i)

/-- Actual many-particle normalized orthogonal projection coefficient
from the independent sphere integral equals the exact coefficient
tensor already used in B01. -/
theorem chargedB01ExpandedInput_projection {I : Type*} [Fintype I] {q : ℕ}
    (D : ℕ) (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (j : Fin (q+1)→Fin (D+1)) :
    chargedB01TensorIntegral (q+1) (fun x φ=>
      star (∏ i,hol (D-(j i).val) (j i).val (x i) (φ i))*
        chargedB01ExpandedInput D f g T x φ) /
        (∏ i,chartInner (hol (D-(j i).val) (j i).val)
          (hol (D-(j i).val) (j i).val)) =
      chargedQPPhysicalTensorCoeff T (chargedB01PhysicalLabelCoeff D f g) j := by
  classical
  unfold chargedB01ExpandedInput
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
  unfold chargedQPPhysicalTensorCoeff
  simp only [chargedB01PhysicalLabelCoeff_sum]
  simp_rw [Fintype.prod_sum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold chargedB01ExpandedCoeff
  rw [Finset.prod_mul_distrib]
  ring

end FQHEResearch
