import FQHEResearch.JainUnshiftedProjected
import Mathlib.Algebra.MvPolynomial.Rename

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainActualPermutationParity
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainSlaterFactor

abbrev Part (n : ℕ) := Fin n × Bool

def permRelabel {n : ℕ} (τ : Equiv.Perm (Part n)) :
    Equiv.Perm (Part n) ≃ Equiv.Perm (Part n) where
  toFun σ := τ.symm.trans σ
  invFun σ := τ.trans σ
  left_inv σ := by apply Equiv.ext; intro i; change σ (τ.symm (τ i)) = σ i; simp
  right_inv σ := by apply Equiv.ext; intro i; change σ (τ (τ.symm i)) = σ i; simp

def familyRelabel {n q : ℕ} (τ : Equiv.Perm (Part n)) :
    (Fin q → Equiv.Perm (Part n)) ≃ (Fin q → Equiv.Perm (Part n)) where
  toFun π f := permRelabel τ (π f)
  invFun π f := (permRelabel τ).symm (π f)
  left_inv π := by funext f; apply Equiv.symm_apply_apply
  right_inv π := by funext f; apply Equiv.apply_symm_apply

theorem relabel_input {n q : ℕ} (τ : Equiv.Perm (Part n))
    (π : Fin q → Equiv.Perm (Part n)) (i : Part n) :
    inputExponent (familyRelabel τ π) i=inputExponent π (τ.symm i) := rfl

theorem relabel_output {n q : ℕ} (τ : Equiv.Perm (Part n))
    (π : Fin q → Equiv.Perm (Part n)) (σ : Equiv.Perm (Part n)) (i : Part n) :
    unshiftedOutput (familyRelabel τ π) (permRelabel τ σ) i=
      unshiftedOutput π σ (τ.symm i) := rfl

theorem relabel_monomial_exponents {n q : ℕ} (τ : Equiv.Perm (Part n))
    (π : Fin q → Equiv.Perm (Part n)) (σ : Equiv.Perm (Part n)) :
    Finsupp.mapDomain τ (exponentVector (unshiftedOutput π σ)) =
      exponentVector (unshiftedOutput (familyRelabel τ π) (permRelabel τ σ)) := by
  change Finsupp.mapDomain (⇑τ.toEmbedding) _ = _
  rw [← Finsupp.embDomain_eq_mapDomain τ.toEmbedding]
  ext i
  obtain ⟨j,rfl⟩ := τ.surjective i
  change (Finsupp.embDomain τ.toEmbedding (exponentVector (unshiftedOutput π σ))) (τ.toEmbedding j) = _
  rw [Finsupp.embDomain_apply]
  change unshiftedOutput π σ j=unshiftedOutput (familyRelabel τ π) (permRelabel τ σ) (τ j)
  rw [relabel_output,Equiv.symm_apply_apply]

theorem relabel_physical_prod {n q : ℕ} (M : ℝ) (τ : Equiv.Perm (Part n))
    (π : Fin q → Equiv.Perm (Part n)) (σ : Equiv.Perm (Part n)) :
    (∏ i,physicalWeight M (fun c => (inputExponent (familyRelabel τ π) c : ℝ))
      (permRelabel τ σ i) i) =
      ∏ i,physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i := by
  calc
    _ = ∏ i,physicalWeight M (fun c => (inputExponent π c : ℝ))
        (σ (τ.symm i)) (τ.symm i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [physicalWeight,Matrix.of_apply,relabel_input] <;> rfl
    _ = _ := τ.symm.prod_comp (fun i : Part n => physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i)

theorem swap_relabel_sign {n : ℕ} (a b : Part n) (hne : a≠b)
    (σ : Equiv.Perm (Part n)) :
    ((sign (permRelabel (Equiv.swap a b) σ) : ℤ) : ℝ)=
      -((sign σ : ℤ) : ℝ) := by
  unfold permRelabel
  change ((sign ((Equiv.swap a b).symm.trans σ) : ℤ) : ℝ)=_
  rw [sign_trans,sign_symm,sign_swap hne]
  simp

theorem swap_relabel_vandermonde {n q : ℕ} (a b : Part n) (hne : a≠b)
    (π : Fin q → Equiv.Perm (Part n)) :
    vandermondeSign (familyRelabel (Equiv.swap a b) π)=
      (-1 : ℝ)^q*vandermondeSign π := by
  unfold vandermondeSign
  change (∏ f,((sign (permRelabel (Equiv.swap a b) (π f)) : ℤ) : ℝ))=_
  have hf : ∀ f : Fin q, ((sign (permRelabel (Equiv.swap a b) (π f)) : ℤ) : ℝ) = (-1 : ℝ) * ((sign (π f) : ℤ) : ℝ) := fun f => (swap_relabel_sign a b hne (π f)).trans (neg_one_mul _).symm
  simp_rw [hf]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem swap_relabel_termWeight {n q : ℕ} (M : ℝ) (a b : Part n) (hne : a≠b)
    (π : Fin q → Equiv.Perm (Part n)) (σ : Equiv.Perm (Part n)) :
    termWeight M (familyRelabel (Equiv.swap a b) π) (permRelabel (Equiv.swap a b) σ)=
      (-1 : ℝ)^(q+1)*termWeight M π σ := by
  unfold termWeight
  rw [swap_relabel_vandermonde a b hne,relabel_physical_prod]
  simp only [Units.smul_def,zsmul_eq_mul]
  rw [swap_relabel_sign a b hne,pow_succ]
  ring

/-- Actual unshifted projected Slater polynomial transforms by
(-1)^(q+1) under swapping any two actual electronic variables.
The proof is a signed bijective reindexing of every q Vandermonde
permutation and every Slater row permutation, not a symmetry
postulate. -/
theorem actual_unshifted_swap_parity (n q : ℕ) (M : ℝ)
    (a b : Part n) (hne : a≠b) :
    MvPolynomial.rename (Equiv.swap a b) (unshiftedProjectedPolynomial n q M)=
      MvPolynomial.C ((-1 : ℝ)^(q+1))*unshiftedProjectedPolynomial n q M := by
  classical
  unfold unshiftedProjectedPolynomial
  simp only [map_sum,MvPolynomial.rename_monomial,Finset.mul_sum]
  rw [← (familyRelabel (q:=q) (Equiv.swap a b)).sum_comp]
  apply Finset.sum_congr rfl
  intro π _
  rw [← (permRelabel (Equiv.swap a b)).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  rw [relabel_monomial_exponents]
  rw [swap_relabel_termWeight M a b hne]
  -- Both reindexings are involutions (swap is self-inverse).
  have hπ : familyRelabel (Equiv.swap a b) (familyRelabel (Equiv.swap a b) π)=π := by
    funext f
    apply Equiv.ext
    intro i
    simp [familyRelabel,permRelabel]
  have hσ : permRelabel (Equiv.swap a b) (permRelabel (Equiv.swap a b) σ)=σ := by
    apply Equiv.ext
    intro i
    simp [permRelabel]
  rw [hπ,hσ,MvPolynomial.C_mul_monomial]

end FQHEResearch.JainActualPermutationParity
