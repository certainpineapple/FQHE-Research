import FQHEResearch.ChargedPhysicalRows
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FQHEResearch
open Polynomial Equiv Equiv.Perm
open scoped BigOperators

def chargedInputExponent {s : ℕ} (π τ : Equiv.Perm (Fin s)) (i : Fin s) : ℕ :=
  (π i).val+(τ i).val

noncomputable def chargedPhysicalRowWeight {a : ℕ} (κ : ℂ)
    (r : Fin 2 × Fin a) (k : ℕ) : ℂ :=
  if r.1=0 then κ+((r.2.val+1:ℕ):ℂ)/2-(k:ℂ) else (k:ℂ)-(r.2.val:ℂ)/2

def chargedPhysicalRowExponent {a : ℕ} (r : Fin 2 × Fin a) (k : ℕ) : ℕ :=
  if r.1=0 then r.2.val+k else r.2.val+k-1

noncomputable def chargedExponentVector {s : ℕ} (m : Fin s→ℕ) : Fin s→₀ℕ :=
  Finsupp.equivFunOnFinite.symm m

/-- The actual coefficient polynomial: all Δ² terms and all tensor
basis assignments are retained. Tensor antisymmetry is not assumed
by this definition; it is an independent property of a wedge input. -/
noncomputable def chargedProjectedTensor {a s : ℕ} (κ : ℂ)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) : MvPolynomial (Fin s) ℂ :=
  ∑ π : Equiv.Perm (Fin s), ∑ τ : Equiv.Perm (Fin s),
    ∑ r : Fin s→Fin 2 × Fin a,
      MvPolynomial.monomial
        (chargedExponentVector (fun i=>chargedPhysicalRowExponent (r i) (chargedInputExponent π τ i)))
        (((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ)*T r*
          ∏ i, chargedPhysicalRowWeight κ (r i) (chargedInputExponent π τ i))

theorem chargedProjectedTensor_coeff {a s : ℕ} (κ : ℂ)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) (m : Fin s→ℕ) :
    MvPolynomial.coeff (chargedExponentVector m) (chargedProjectedTensor κ T) =
      ∑ π : Equiv.Perm (Fin s), ∑ τ : Equiv.Perm (Fin s),
        ∑ r : Fin s→Fin 2 × Fin a,
          if ∀ i,chargedPhysicalRowExponent (r i) (chargedInputExponent π τ i)=m i then
            ((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ)*T r*
              ∏ i, chargedPhysicalRowWeight κ (r i) (chargedInputExponent π τ i)
          else 0 := by
  classical
  unfold chargedProjectedTensor
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : ∀ i,chargedPhysicalRowExponent (r i) (chargedInputExponent π τ i)=m i
  · have he := congrArg chargedExponentVector (funext h)
    simp [h,he]
  · have he : chargedExponentVector (fun i=>chargedPhysicalRowExponent (r i) (chargedInputExponent π τ i)) ≠
        chargedExponentVector m := by
      intro he
      apply h
      exact congrFun (Finsupp.equivFunOnFinite.symm.injective he)
    simp [h,he,Ne.symm he]

end FQHEResearch
