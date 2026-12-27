import FQHEResearch.ChargedVandermondeExpansion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedProjectionMonomial {a s : ℕ} (κ : ℂ)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) (d : Fin s→₀ℕ) :
    MvPolynomial (Fin s) ℂ :=
  ∑ r : Fin s→Fin 2 × Fin a,
    MvPolynomial.monomial
      (chargedExponentVector (fun i=>chargedPhysicalRowExponent (r i) (d i)))
      (T r*∏ i, chargedPhysicalRowWeight κ (r i) (d i))

noncomputable def chargedProjectionLinear {a s : ℕ} (κ : ℂ)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) :
    MvPolynomial (Fin s) ℂ →ₗ[ℂ] MvPolynomial (Fin s) ℂ :=
  Finsupp.linearCombination ℂ (chargedProjectionMonomial κ T)

theorem chargedProjectionLinear_monomial {a s : ℕ} (κ : ℂ)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) (d : Fin s→₀ℕ) (c : ℂ) :
    chargedProjectionLinear κ T (MvPolynomial.monomial d c) =
      c • chargedProjectionMonomial κ T d := by
  change Finsupp.linearCombination ℂ (chargedProjectionMonomial κ T) (Finsupp.single d c)=_
  simp

theorem chargedExponentMonomial {s : ℕ} (m : Fin s→ℕ) (c : ℂ) :
    MvPolynomial.C c * (∏ i : Fin s,(MvPolynomial.X i : MvPolynomial (Fin s) ℂ)^m i) =
      MvPolynomial.monomial (chargedExponentVector m) c := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
  · simp [chargedExponentVector]
  all_goals simp

theorem chargedProjectedTensor_eq_projection_DeltaSq {a s : ℕ} (κ : ℂ)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) :
    chargedProjectionLinear κ T ((chargedVandermonde : MvPolynomial (Fin s) ℂ)^2) =
      chargedProjectedTensor κ T := by
  classical
  rw [chargedVandermonde_sq_expansion]
  simp only [map_sum,chargedExponentMonomial,chargedProjectionLinear_monomial,
    chargedProjectionMonomial,Finset.smul_sum,chargedProjectedTensor]
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  apply Finset.sum_congr rfl
  intro r hr
  have he (i : Fin s) : (Finsupp.equivFunOnFinite.symm (chargedInputExponent π τ)) i =
      chargedInputExponent π τ i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (chargedInputExponent π τ)) i
  simp only [chargedExponentVector,he,Algebra.smul_def]
  change MvPolynomial.C (((Equiv.Perm.sign π : ℤ):ℂ)*((Equiv.Perm.sign τ : ℤ):ℂ)) *
    MvPolynomial.monomial _ _ = _
  rw [MvPolynomial.C_mul_monomial]
  congr 1
  ring

end FQHEResearch
