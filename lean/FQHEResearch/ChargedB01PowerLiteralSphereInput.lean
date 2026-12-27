import FQHEResearch.ChargedB01PowerIntegralBinding
import FQHEResearch.ChargedB01HomogeneousChart

namespace FQHEResearch
open Polynomial JainSphereChart
open Equiv Equiv.Perm
open scoped BigOperators

/-- Actual product of arbitrary coefficient-tensor spinor orbitals,
before Jastrow multiplication. In particular a Slater determinant
is obtained from an alternating coefficient tensor. -/
noncomputable def chargedB01PowerSphereInput {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (f g : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    (x φ : Fin (q+1)→ℝ) : ℂ :=
  (∑ r,T r*∏ i,chargedB01SpinorChart m (f (r i)) (g (r i)) (x i) (φ i)) *
    chargedB01SphereVandermonde q x φ^power

/-- The input used in the actual many-particle integral is the
pointwise homogeneous Slater/CF input times Jastrow power, not just
an independently named expanded coefficient model. -/
theorem chargedB01PowerExpandedInput_literal {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (f g : I→ℂ[X]) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) (x φ : Fin (q+1)→ℝ) :
    chargedB01PowerExpandedInput power (power*q+m) f g T x φ=
      chargedB01PowerSphereInput power m f g T x φ := by
  classical
  unfold chargedB01PowerExpandedInput chargedB01PowerSphereInput
  rw [chargedB01SphereVandermonde_power,Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  let c : ℂ := T r*chargedPowerCopySign π
  let a : Fin (q+1)→chargedB01InputLabel (power*q+m)→ℂ := fun i l=>
    chargedB01InputWeight (power*q+m) f g (r i) (chargedPowerInputExponent π i) l*
      JainSpherePhysicalRows.rowInput (power*q+m) l.2.val l.1 (x i) (φ i)
  have he (l : Fin (q+1)→chargedB01InputLabel (power*q+m)) :
      chargedB01PowerExpandedCoeff power (power*q+m) f g T (r,π,l)*
        (∏ i,JainSpherePhysicalRows.rowInput (power*q+m) (l i).2.val (l i).1 (x i) (φ i))=
      c*(∏ i,a i (l i)) := by
    unfold chargedB01PowerExpandedCoeff c a
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [he,←Finset.mul_sum,←Fintype.prod_sum]
  have ha (i : Fin (q+1)) : (∑ l,a i l)=
      chargedB01SpinorChart m (f (r i)) (g (r i)) (x i) (φ i)*
        hol (power*q-chargedPowerInputExponent π i) (chargedPowerInputExponent π i) (x i) (φ i) := by
    unfold a
    apply chargedB01InputMode_sum_row
    · exact chargedPowerInputExponent_bound π i
    · exact hfg (r i)
  simp_rw [ha]
  rw [Finset.prod_mul_distrib]
  unfold c
  ring

end FQHEResearch
