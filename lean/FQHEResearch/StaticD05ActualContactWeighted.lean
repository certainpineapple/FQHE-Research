import FQHEResearch.StaticD05ActualPairRowLinear
import FQHEResearch.StaticD05Gram

/-! The actual positive contact is exactly the squared mass of its
weighted row vector. This is not an abstract model operator. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

def actualRowWeight (p : ℕ) (r : Fin 4) : ℝ :=
  ![1,1/2,1/2,if p=1 then 0 else 1] r

private theorem actual_row_weight_nonneg (p : ℕ) (r : Fin 4) :
    0 ≤ actualRowWeight p r := by
  fin_cases r <;> norm_num [actualRowWeight] <;> split_ifs <;> norm_num

def weightedPairRow (p : ℕ) (i j : Fin s) (F : Wave s)
    (a : Pattern s × Fin 4) : P s :=
  if a.1 i=false ∧ a.1 j=false then
    C ((Real.sqrt (planeWeight p / 2 * actualRowWeight p a.2):ℝ):ℂ) *
      actualPairRow p i j F a.1 a.2 else 0

theorem weighted_pair_row_norm_sq (p : ℕ) (i j : Fin s) (F : Wave s)
    (a : Pattern s × Fin 4) :
    ‖weightedPairRow p i j F a‖^2 =
      if a.1 i=false ∧ a.1 j=false then
        (planeWeight p / 2) * actualRowWeight p a.2 * ‖actualPairRow p i j F a.1 a.2‖^2
      else 0 := by
  unfold weightedPairRow
  split_ifs
  · rw [C_mul',norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
    exact mul_nonneg (div_nonneg (planeWeight_pos p).le (by norm_num))
      (actual_row_weight_nonneg p a.2)
  · simp

theorem actual_row_energy_sum (p : ℕ) (i j : Fin s) (F : Wave s) (b : Pattern s) :
    actualRowEnergy p i j F b =
      ∑ r : Fin 4,actualRowWeight p r * ‖actualPairRow p i j F b r‖^2 := by
  by_cases h : p=1 <;>
    simp [actualRowEnergy,actualRowWeight,Fin.sum_univ_succ,h,add_assoc]

theorem contact_weighted_mass {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) :
    contact i j p F = Four.mass (weightedPairRow p i j F) := by
  rw [actual_contact_rows hp hne]
  unfold Four.mass
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b i=false ∧ b j=false
  · simp only [weighted_pair_row_norm_sq,if_pos h,actual_row_energy_sum,Finset.mul_sum,mul_assoc]
  · simp [weighted_pair_row_norm_sq,h]

theorem weighted_pair_row_sum {T : Type*} (S : Finset T) (p : ℕ) (i j : Fin s)
    (F : T → Wave s) (a : Pattern s × Fin 4) :
    weightedPairRow p i j (∑ t ∈ S,F t) a = ∑ t ∈ S, weightedPairRow p i j (F t) a := by
  by_cases h : a.1 i=false ∧ a.1 j=false
  · simp [weightedPairRow,h,actual_pair_row_sum,Finset.mul_sum]
  · simp [weightedPairRow,h]

theorem weighted_pair_row_smul (p : ℕ) (i j : Fin s) (F : Wave s) (c : ℂ)
    (a : Pattern s × Fin 4) :
    weightedPairRow p i j (c • F) a = c • weightedPairRow p i j F a := by
  by_cases h : a.1 i=false ∧ a.1 j=false
  · simp only [weightedPairRow,if_pos h,actual_pair_row_smul,← C_mul']
    ring
  · simp [weightedPairRow,h]

end
end FQHEResearch.StaticD05
