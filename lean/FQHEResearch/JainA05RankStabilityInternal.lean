import FQHEResearch.JainA05RankStabilityOrdinary
import FQHEResearch.JainA05RankStabilityB01

/-! Paper I, §11. The internal columns are the actual degree-t
determinants of the occupied rows in Eq. (min:ebase). -/

open Polynomial
open MvPolynomial (homogeneousComponent)
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal JainA02OperatorDeterminant

variable {n p q : ℕ}

theorem clearedPair_grade (p q L : ℕ) (i : Fin (2*n)) :
    RowGrade (clearedPair p q L i) (rowWeight i) := by
  simp only [RowGrade, clearedPair, rowWeight]
  split_ifs <;> constructor <;> intro k hk
  all_goals
    simp only [shiftedD, coeff_X_pow, coeff_zero, coeff_C_mul, coeff_neg] at hk
    try split_ifs at hk
  all_goals
    try simp only [coeff_C_mul, coeff_X_pow, coeff_zero] at hk
  all_goals try split_ifs at hk
  all_goals first | omega | simp at hk

/-- No shift on the internal rows. The highest label gives
p(2n−1) X^(n−1) − X^n∂, equivalently (p(2n−1)+n)e_{n−1}−d_n. -/
noncomputable def internal (n q p t : ℕ) (S : Finset (Fin (2*n))) : P q :=
  if h : S.card = q+1 then
    homogeneousComponent t (localDet p (fun i => clearedPair p (2*n-1) 0 (S.orderEmbOfFin h i)))
  else 0

theorem internal_card (p t : ℕ) (S : Finset (Fin (2*n))) (h : internal n q p t S ≠ 0) :
    S.card = q+1 := by
  by_contra he
  simp [internal, he] at h

theorem internal_grade (p t : ℕ) (S : Finset (Fin (2*n))) (h : internal n q p t S ≠ 0) :
    weight rowWeight S + p*(q+1).choose 2 = t+(q+1) := by
  have hc := internal_card p t S h
  rw [internal, dif_pos hc] at h
  have hv : weight rowWeight S = ∑ i, rowWeight (S.orderEmbOfFin hc i) := by
    simpa only [Finset.map_orderEmbOfFin_univ] using
      Finset.sum_map Finset.univ (S.orderEmbOfFin hc).toEmbedding rowWeight
  rw [hv]
  exact localDet_grade p t _ _ (fun i => clearedPair_grade p (2*n-1) 0 _) h

theorem internal_mem (n q p t : ℕ) (S : Finset (Fin (2*n))) :
    internal n q p t S ∈ Ugrade q p t := by
  unfold internal
  split
  · exact localDet_component_mem p t _ _ (fun i => clearedPair_grade p (2*n-1) 0 _)
  · exact Submodule.zero_mem _

theorem localDet_row_perm (p : ℕ) (r : Fin (q+1) → Row)
    (σ : Equiv.Perm (Fin (q+1))) :
    localDet p (r ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • localDet p r := by
  unfold localDet operatorDet
  rw [Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [signedSweep, Function.comp_apply, Equiv.coe_mulLeft, map_mul,
    Equiv.Perm.mul_apply, smul_smul]
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Units.val_mul, Int.cast_mul, ← mul_assoc, hs, one_mul]

end FQHEResearch.JainA05RankStability.Exterior
