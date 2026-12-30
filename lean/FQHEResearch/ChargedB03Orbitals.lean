import FQHEResearch.JainA05RankStabilityDegree
import FQHEResearch.ChargedB05Commutator
import FQHEResearch.ChargedB05Alternation
import FQHEResearch.ChargedB05Minor

/-! Two first-order chains and explicit dual coordinates. The slope
is D/(m+2) in the physical shell and (D+1)/(m+1) in the inner shell. -/

namespace FQHEResearch.SingleHole
open Polynomial Exciton JainA05LocalRows JainA05LocalOrders JainA05RankStability.Exterior

variable {D m j : ℕ}

noncomputable def upper (s : ℂ) (j : ℕ) : Row :=
  ((-s) • derivative (X^j),X^j)

noncomputable def slope (D m : ℕ) : ℂ := D / ((m:ℂ)+2)

theorem upper_coeff (s : ℂ) (j i : ℕ) :
    (upper s j).1.coeff i = -s * ((if i+1 = j then 1 else 0) * ((i:ℂ)+1)) := by
  simp only [upper,coeff_smul,smul_eq_mul,coeff_derivative,coeff_X_pow]

theorem upper_grade (s : ℂ) (j : ℕ) : RowGrade (upper s j) j := by
  refine ⟨fun i hi => ?_,?_⟩
  · by_contra h
    simp [upper_coeff,h] at hi
  · simp [upper,coeff_X_pow]

theorem upper_low (D : ℕ) (hj : j ≤ m+2) :
    upper (slope D m) j ∈ chargedOriginalRowSpace m (D:ℂ) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · rw [upper_coeff,if_neg (by omega),zero_mul,mul_zero]
  · simp [upper,coeff_X_pow,show i ≠ j by omega]
  rw [upper_coeff]
  change _ = _ * (X^j : ℂ[X]).coeff (m+2)
  rw [coeff_X_pow]
  by_cases h : m+2 = j
  · have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : m+2 ≠ 0)
    rw [if_pos h,slope,Nat.cast_add,Nat.cast_one]
    field_simp
    ring_nf
    simp
  simp [h]

theorem derive_e (j : ℕ) : rowDeriv (e j) = (j:ℂ) • e (j-1) := by
  simp [rowDeriv,e,derivative_X_pow,Polynomial.smul_eq_C_mul]

theorem derive_upper (s : ℂ) (j : ℕ) :
    rowDeriv (upper s j) = (j:ℂ) • upper s (j-1) := by
  have hd : derivative (X^j : ℂ[X]) = (j:ℂ) • X^(j-1) := by
    rw [derivative_X_pow,Polynomial.smul_eq_C_mul]
  simp only [upper,rowDeriv,map_smul,hd,Prod.smul_fst,Prod.smul_snd]
  exact Prod.ext (smul_comm _ _ _) rfl

noncomputable def lowerCoord (s : ℂ) (j : ℕ) : Row →ₗ[ℂ] ℂ :=
  (lcoeff ℂ j).comp (LinearMap.fst ℂ _ _ + s • derivative.comp (LinearMap.snd ℂ _ _))

noncomputable def upperCoord (j : ℕ) : Row →ₗ[ℂ] ℂ :=
  (lcoeff ℂ j).comp (LinearMap.snd ℂ _ _)

@[simp] theorem lowerCoord_e (s : ℂ) (j i : ℕ) :
    lowerCoord s j (e i) = if j = i then 1 else 0 := by
  simp [lowerCoord,e,coeff_X_pow]

@[simp] theorem lowerCoord_upper (s : ℂ) (j i : ℕ) :
    lowerCoord s j (upper s i) = 0 := by
  simp [lowerCoord,upper]

@[simp] theorem upperCoord_e (j i : ℕ) : upperCoord j (e i) = 0 := by
  simp [upperCoord,e]

@[simp] theorem upperCoord_upper (s : ℂ) (j i : ℕ) :
    upperCoord j (upper s i) = if j = i then 1 else 0 := by
  simp [upperCoord,upper,coeff_X_pow]

end FQHEResearch.SingleHole
