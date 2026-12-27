import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Complex.Basic

namespace FQHEResearch
open Matrix
open scoped BigOperators

variable {b c : ℕ}

/-- Dual tensor product of a one-dimensional interpolation grid. The row
index is the desired tuple of monomial powers, each strictly below c. -/
noncomputable def chargedB02GridCoeff (x : Fin c→ℂ) (r : Fin b→Fin c) :
    ((Fin b→Fin c)→ℂ) →ₗ[ℂ] ℂ where
  toFun y := ∑ t : Fin b→Fin c,(∏ i,(vandermonde x)⁻¹ (r i) (t i))*y t
  map_add' y z := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a y := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    exact mul_left_comm _ _ _

theorem chargedB02GridCoeff_monomial (x : Fin c→ℂ) (hx : Function.Injective x)
    (r s : Fin b→Fin c) :
    chargedB02GridCoeff x r (fun t=>∏ i,x (t i)^(s i).val) = if r=s then 1 else 0 := by
  classical
  have h (i : Fin b) :
      ∑ j,(vandermonde x)⁻¹ (r i) j*x j^(s i).val = if r i=s i then 1 else 0 := by
    have hM := Matrix.nonsing_inv_mul (vandermonde x)
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
    simpa only [Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin c) (Fin c) ℂ=>M (r i) (s i)) hM
  change ∑ t : Fin b→Fin c,(∏ i,(vandermonde x)⁻¹ (r i) (t i))*(∏ i,x (t i)^(s i).val)=_
  simp only [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin b) (j : Fin c)=>(vandermonde x)⁻¹ (r i) j*x j^(s i).val)]
  simp_rw [h]
  split
  · next he => subst s; simp
  · next he =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Evaluation of the dual grid row on a whole alternant. No
invertibility of a many-body overlap matrix is required. -/
theorem chargedB02GridCoeff_alternant (x : Fin c→ℂ) (hx : Function.Injective x)
    (r s : Fin b→Fin c) :
    chargedB02GridCoeff x r (fun t=>
      (Matrix.of (fun i j : Fin b=>x (t j)^(s i).val)).det) =
      ∑ π : Equiv.Perm (Fin b),((Equiv.Perm.sign π : ℤ):ℂ)*
        (if r=s ∘ π then 1 else 0) := by
  classical
  have h :
      (fun t : Fin b→Fin c=>(Matrix.of (fun i j : Fin b=>x (t j)^(s i).val)).det) =
        ∑ π : Equiv.Perm (Fin b),((Equiv.Perm.sign π : ℤ):ℂ) •
          (fun t : Fin b→Fin c=>∏ i,x (t i)^(s (π i)).val) := by
    funext t
    simp only [Matrix.det_apply,Matrix.of_apply,Units.smul_def,zsmul_eq_mul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,map_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [map_smul,smul_eq_mul]
  exact congrArg (fun z : ℂ=>((Equiv.Perm.sign π : ℤ):ℂ)*z)
    (chargedB02GridCoeff_monomial x hx r (s ∘ π))

end FQHEResearch
