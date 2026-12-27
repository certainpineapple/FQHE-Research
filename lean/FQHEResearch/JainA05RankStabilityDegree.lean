import FQHEResearch.JainA05RankStabilityEuler
import FQHEResearch.JainA05RowPermutation

/-! Paper I, §11. The total weight of the occupied rows fixes
the ordinary degree of every surviving monomial. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowPermutation JainA02OperatorDeterminant JainA02RelativeIdeal
open JainA02OriginalSinglet JainA02HighestWeightDegree JainA02PhysicalSU2

variable {q : ℕ}

theorem localDet_Euler (p : ℕ) (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, RowGrade (r i) (w i)) :
    globalEuler (localDet p r) =
      C (((∑ i, w i) + p*(q+1).choose 2 : ℕ) - ((q+1 : ℕ) : ℂ)) * localDet p r := by
  have hv : globalEuler ((chargedVandermonde : P q)^p) =
      C ((p : ℂ)*((q+1).choose 2 : ℕ)) * (chargedVandermonde^p) := by
    rw [charged_eq_Delta]
    exact Euler_pow _ _ (Euler_Delta q) p
  unfold localDet operatorDet globalEuler
  rw [vector_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs := sweep_Euler (fun i => r (σ i)) (fun i => w (σ i)) (fun i => hr (σ i))
    _ (List.nodup_finRange _) _ _ hv
  have hl : (List.finRange (q+1)).toFinset = Finset.univ := by ext i; simp
  have he : (∑ i ∈ (List.finRange (q+1)).toFinset, ((w (σ i) : ℂ)-1)) +
      (p : ℂ)*((q+1).choose 2 : ℕ) =
      (((∑ i, w i) + p*(q+1).choose 2 : ℕ) - ((q+1 : ℕ) : ℂ)) := by
    rw [hl, Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => (w i : ℂ))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    ring
  rw [he, globalEuler] at hs
  simp only [signedSweep, Algebra.smul_def, MvPolynomial.algebraMap_eq, vector_C_mul, hs]
  ring

theorem localDet_coeff_grade (p : ℕ) (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, RowGrade (r i) (w i)) (d : Fin (q+1) →₀ ℕ)
    (hd : coeff d (localDet p r) ≠ 0) :
    (∑ i, w i) + p*(q+1).choose 2 = (∑ i, d i) + (q+1) := by
  have he := congrArg (coeff d) (localDet_Euler p r w hr)
  rw [globalEuler, vector_euler_coeff, coeff_C_mul] at he
  have hz := (sub_eq_iff_eq_add.mp (mul_right_cancel₀ hd he).symm)
  unfold subsetDegree at hz
  exact_mod_cast hz

end FQHEResearch.JainA05RankStability.Exterior
