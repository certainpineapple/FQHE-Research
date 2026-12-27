import FQHEResearch.ChargedProjectedTensor
import FQHEResearch.ChargedAllSlotAlternation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FQHEResearch
open Matrix Equiv Equiv.Perm
open scoped BigOperators

noncomputable def chargedWedgeTensor {a s : ℕ}
    (A : Matrix (Fin s) (Fin 2 × Fin a) ℂ)
    (r : Fin s→Fin 2 × Fin a) : ℂ :=
  (A.submatrix id r).det

theorem chargedWedgeTensor_alt {a s : ℕ}
    (A : Matrix (Fin s) (Fin 2 × Fin a) ℂ) :
    chargedTensorAlt (chargedWedgeTensor A) := by
  classical
  intro r i j hne
  have he : A.submatrix id (r ∘ Equiv.swap i j) =
      (A.submatrix id r).submatrix id (Equiv.swap i j) := rfl
  rw [chargedWedgeTensor,chargedWedgeTensor,he,Matrix.det_permute',Equiv.Perm.sign_swap hne]
  simp

theorem chargedWedgeTensor_det_mul {a s : ℕ}
    (A : Matrix (Fin s) (Fin 2 × Fin a) ℂ)
    (B : Matrix (Fin 2 × Fin a) (Fin s) ℂ) :
    (∑ r : Fin s→Fin 2 × Fin a, (chargedWedgeTensor A r*∏ i,B (r i) i)) =
      (A*B).det := by
  classical
  simp only [chargedWedgeTensor, Matrix.det_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, id, Units.smul_def, zsmul_eq_mul]
  simp_rw [Fintype.prod_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.prod_mul_distrib]
  ring

noncomputable def chargedPhysicalRestricted {a s : ℕ} (κ : ℂ)
    (k m : Fin s→ℕ) : Matrix (Fin 2 × Fin a) (Fin s) ℂ :=
  fun r i=>if chargedPhysicalRowExponent r (k i)=m i then
    chargedPhysicalRowWeight κ r (k i) else 0

theorem chargedProjectedTensor_coeff_det {a s : ℕ} (κ : ℂ)
    (A : Matrix (Fin s) (Fin 2 × Fin a) ℂ) (m : Fin s→ℕ) :
    MvPolynomial.coeff (chargedExponentVector m) (chargedProjectedTensor κ (chargedWedgeTensor A)) =
      ∑ π : Equiv.Perm (Fin s), ∑ τ : Equiv.Perm (Fin s),
        (((sign π : ℤ):ℂ)*((sign τ : ℤ):ℂ)*
          (A*chargedPhysicalRestricted κ (chargedInputExponent π τ) m).det) := by
  classical
  rw [chargedProjectedTensor_coeff]
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [←chargedWedgeTensor_det_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : ∀ i,chargedPhysicalRowExponent (r i) (chargedInputExponent π τ i)=m i
  · simp only [if_pos h]
    have he : (∏ i, chargedPhysicalRestricted κ (chargedInputExponent π τ) m (r i) i) =
        ∏ i,chargedPhysicalRowWeight κ (r i) (chargedInputExponent π τ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [chargedPhysicalRestricted,h i]
    rw [he]
    ring
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : (∏ j,chargedPhysicalRestricted κ (chargedInputExponent π τ) m (r j) j)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [chargedPhysicalRestricted,hi])
    simp [h,hz]

end FQHEResearch
