import FQHEResearch.ChargedB01HomogeneousChart

namespace FQHEResearch
open Polynomial JainSphereChart
open Equiv Equiv.Perm
open scoped BigOperators

/-- Homogeneous Vandermonde determinant; its square is precisely
the Jastrow factor in the Haldane sphere convention (constant
determinant sign drops out). -/
noncomputable def chargedB01SphereVandermonde (q : ℕ) (x φ : Fin (q+1)→ℝ) : ℂ :=
  ∑ π : Equiv.Perm (Fin (q+1)),((sign π : ℤ):ℂ)*
    ∏ i,hol (q-(π i).val) (π i).val (x i) (φ i)

theorem chargedB01SphereVandermonde_sq (q : ℕ) (x φ : Fin (q+1)→ℝ) :
    chargedB01SphereVandermonde q x φ^2 =
      ∑ π : Equiv.Perm (Fin (q+1)),∑ τ : Equiv.Perm (Fin (q+1)),
        (((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))*
        ∏ i,hol (2*q-chargedInputExponent π τ i)
          (chargedInputExponent π τ i) (x i) (φ i) := by
  unfold chargedB01SphereVandermonde
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  have he : (∏ i,hol (q-(π i).val) (π i).val (x i) (φ i)) *
      (∏ i,hol (q-(τ i).val) (τ i).val (x i) (φ i)) =
      ∏ i,hol (2*q-chargedInputExponent π τ i)
        (chargedInputExponent π τ i) (x i) (φ i) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hol_mul]
    change hol (q-(π i).val+(q-(τ i).val)) ((π i).val+(τ i).val) _ _ =
      hol (2*q-((π i).val+(τ i).val)) ((π i).val+(τ i).val) _ _
    congr 1 <;> omega
  rw [←he]
  ring

/-- Actual product of arbitrary coefficient-tensor spinor orbitals,
before Jastrow multiplication. In particular a Slater determinant
is obtained from an alternating coefficient tensor. -/
noncomputable def chargedB01SphereInput {I : Type*} [Fintype I] {q : ℕ}
    (m : ℕ) (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (x φ : Fin (q+1)→ℝ) : ℂ :=
  (∑ r,T r*∏ i,chargedB01SpinorChart m (f (r i)) (g (r i)) (x i) (φ i)) *
    chargedB01SphereVandermonde q x φ^2

/-- The input used in the actual many-particle integral is the
pointwise homogeneous Slater/CF input times Jastrow square, not just
an independently named expanded coefficient model. -/
theorem chargedB01ExpandedInput_literal {I : Type*} [Fintype I] {q : ℕ}
    (m : ℕ) (f g : I→ℂ[X]) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) (x φ : Fin (q+1)→ℝ) :
    chargedB01ExpandedInput (2*q+m) f g T x φ=
      chargedB01SphereInput m f g T x φ := by
  classical
  unfold chargedB01ExpandedInput chargedB01SphereInput
  rw [chargedB01SphereVandermonde_sq,Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  let c : ℂ := T r*(((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ))
  let a : Fin (q+1)→chargedB01InputLabel (2*q+m)→ℂ := fun i l=>
    chargedB01InputWeight (2*q+m) f g (r i) (chargedInputExponent π τ i) l*
      JainSpherePhysicalRows.rowInput (2*q+m) l.2.val l.1 (x i) (φ i)
  have he (l : Fin (q+1)→chargedB01InputLabel (2*q+m)) :
      chargedB01ExpandedCoeff (2*q+m) f g T (r,π,τ,l)*
        (∏ i,JainSpherePhysicalRows.rowInput (2*q+m) (l i).2.val (l i).1 (x i) (φ i))=
      c*(∏ i,a i (l i)) := by
    unfold chargedB01ExpandedCoeff c a
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [he,←Finset.mul_sum,←Fintype.prod_sum]
  have ha (i : Fin (q+1)) : (∑ l,a i l)=
      chargedB01SpinorChart m (f (r i)) (g (r i)) (x i) (φ i)*
        hol (2*q-chargedInputExponent π τ i) (chargedInputExponent π τ i) (x i) (φ i) := by
    unfold a
    apply chargedB01InputMode_sum_row
    · change (π i).val+(τ i).val≤2*q
      omega
    · exact hfg (r i)
  simp_rw [ha]
  rw [Finset.prod_mul_distrib]
  unfold c
  ring

end FQHEResearch
