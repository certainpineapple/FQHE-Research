import FQHEResearch.ChargedB01PowerPhysicalFinal
import FQHEResearch.ChargedTransformPermutation
import Mathlib.Algebra.MvPolynomial.Rename

namespace FQHEResearch
open Equiv Equiv.Perm
open scoped BigOperators

/-- Particle relabeling of a literal Vandermonde permutation. -/
def chargedPowerPermRelabel {s : ℕ} (τ : Equiv.Perm (Fin s)) :
    Equiv.Perm (Fin s)≃Equiv.Perm (Fin s) where
  toFun σ := τ.symm.trans σ
  invFun σ := τ.trans σ
  left_inv σ := by apply Equiv.ext; intro i; change σ (τ.symm (τ i))=σ i; simp
  right_inv σ := by apply Equiv.ext; intro i; change σ (τ (τ.symm i))=σ i; simp

def chargedPowerFamilyRelabel {p s : ℕ} (τ : Equiv.Perm (Fin s)) :
    chargedPowerCopies p s≃chargedPowerCopies p s where
  toFun π f := chargedPowerPermRelabel τ (π f)
  invFun π f := (chargedPowerPermRelabel τ).symm (π f)
  left_inv π := by funext f; apply Equiv.symm_apply_apply
  right_inv π := by funext f; apply Equiv.apply_symm_apply

theorem chargedPowerFamilyRelabel_exponent {p s : ℕ} (τ : Equiv.Perm (Fin s))
    (π : chargedPowerCopies p s) (i : Fin s) :
    chargedPowerInputExponent (chargedPowerFamilyRelabel τ π) i =
      chargedPowerInputExponent π (τ.symm i) := rfl

theorem chargedPowerPermRelabel_swap_sign {s : ℕ} (a b : Fin s) (hne : a≠b)
    (σ : Equiv.Perm (Fin s)) :
    ((sign (chargedPowerPermRelabel (Equiv.swap a b) σ):ℤ):ℂ)=
      -((sign σ:ℤ):ℂ) := by
  unfold chargedPowerPermRelabel
  change ((sign ((Equiv.swap a b).symm.trans σ):ℤ):ℂ)=_
  rw [sign_trans,sign_symm,sign_swap hne]
  simp

theorem chargedPowerFamilyRelabel_swap_sign {p s : ℕ} (a b : Fin s) (hne : a≠b)
    (π : chargedPowerCopies p s) :
    chargedPowerCopySign (chargedPowerFamilyRelabel (Equiv.swap a b) π)=
      (-1:ℂ)^p*chargedPowerCopySign π := by
  unfold chargedPowerCopySign
  change (∏ f,((sign (chargedPowerPermRelabel (Equiv.swap a b) (π f)):ℤ):ℂ))=_
  have h (f : Fin p) :
      ((sign (chargedPowerPermRelabel (Equiv.swap a b) (π f)):ℤ):ℂ)=
      (-1:ℂ)*((sign (π f):ℤ):ℂ) :=
    (chargedPowerPermRelabel_swap_sign a b hne (π f)).trans (neg_one_mul _).symm
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Arbitrary tensor row assignment and all p Vandermonde copies are
relabelled together. This is not restricted to a selected Slater. -/
theorem chargedPowerPhysicalTensorCoeff_swap {I : Type*} [Fintype I] {p q D : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (W : I→ℕ→Fin (D+1)→ℂ) (j : Fin (q+1)→Fin (D+1))
    (a b : Fin (q+1)) (hne : a≠b) :
    chargedPowerPhysicalTensorCoeff (power:=p) T W (j ∘ Equiv.swap a b)=
      (-1:ℂ)^(p+1)*chargedPowerPhysicalTensorCoeff (power:=p) T W j := by
  classical
  let τ := Equiv.swap a b
  have hτ : τ.symm=τ := by simp [τ]
  unfold chargedPowerPhysicalTensorCoeff
  simp only [Finset.mul_sum]
  rw [←(chargedTuplePerm (J:=I) τ).sum_comp]
  apply Finset.sum_congr rfl
  intro r hr
  rw [←(chargedPowerFamilyRelabel (p:=p) τ).sum_comp]
  apply Finset.sum_congr rfl
  intro π hπ
  change T (r ∘ τ)*chargedPowerCopySign (chargedPowerFamilyRelabel τ π)*
      (∏ i,W ((r ∘ τ) i) (chargedPowerInputExponent (chargedPowerFamilyRelabel τ π) i) ((j ∘ τ) i)) =
      (-1:ℂ)^(p+1)*(T r*chargedPowerCopySign π*
        (∏ i,W (r i) (chargedPowerInputExponent π i) (j i)))
  have ht : T (r ∘ τ)=-T r := hAlt r a b hne
  have hs : chargedPowerCopySign (chargedPowerFamilyRelabel τ π)=
      (-1:ℂ)^p*chargedPowerCopySign π := chargedPowerFamilyRelabel_swap_sign a b hne π
  have hprod : (∏ i,W ((r ∘ τ) i)
      (chargedPowerInputExponent (chargedPowerFamilyRelabel τ π) i) ((j ∘ τ) i)) =
      ∏ i,W (r i) (chargedPowerInputExponent π i) (j i) := by
    simp only [chargedPowerFamilyRelabel_exponent,hτ,Function.comp_apply]
    exact Equiv.prod_comp τ (fun i=>W (r i) (chargedPowerInputExponent π i) (j i))
  rw [ht,hs,hprod,pow_succ]
  ring

/-- Parity of the actual normalized sphere-integral coefficients,
not merely a differential-map parity claim. -/
theorem chargedB01PowerIntegralCoeff_swap {I : Type*} [Fintype I] {q : ℕ}
    (p m : ℕ) (f g : I→Polynomial ℂ) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (j : Fin (q+1)→Fin (p*q+m+1)) (a b : Fin (q+1)) (hne : a≠b) :
    chargedB01PowerIntegralCoeff p m f g T (j ∘ Equiv.swap a b)=
      (-1:ℂ)^(p+1)*chargedB01PowerIntegralCoeff p m f g T j := by
  simp only [chargedB01PowerIntegralCoeff_eq p m f g hfg]
  exact chargedPowerPhysicalTensorCoeff_swap T hAlt _ j a b hne

theorem chargedPowerActualIntegralCoeff_swap (p m q : ℕ)
    (v : chargedLiteralExterior m (q+1))
    (j : Fin (q+1)→Fin (p*q+m+1)) (a b : Fin (q+1)) (hne : a≠b) :
    chargedB01PowerIntegralCoeff p m (chargedPowerPhysicalBasisF p m q) (chargedPowerPhysicalBasisG p m q)
      (chargedLiteralExteriorTensorEquiv m (q+1) v).val (j ∘ Equiv.swap a b)=
      (-1:ℂ)^(p+1)*chargedB01PowerIntegralCoeff p m
        (chargedPowerPhysicalBasisF p m q) (chargedPowerPhysicalBasisG p m q)
        (chargedLiteralExteriorTensorEquiv m (q+1) v).val j :=
  chargedB01PowerIntegralCoeff_swap p m _ _ (chargedPowerPhysicalBasis_bounds p m q) _
    (chargedLiteralExteriorTensorEquiv m (q+1) v).property j a b hne

end FQHEResearch
