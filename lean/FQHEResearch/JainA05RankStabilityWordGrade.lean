import FQHEResearch.JainA05RankStabilityTerms

/-! Paper I, §11. The cross degree contributes its full weight to
the internal Euler degree, even when some rows differentiate. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowPermutation JainA02RelativeIdeal JainA02OriginalSinglet
open JainA02HighestWeightDegree JainA02PhysicalSU2

variable {r : ℕ}

theorem powerWord_Euler (u : List ℕ+) :
    globalEuler (powerWord X u : P r) =
      C (degreeWord u : ℂ) * (powerWord X u : P r) := by
  induction u with
  | nil =>
    change globalEuler (1:P r) = C ((0:ℕ):ℂ) * 1
    rw [globalEuler, show (1 : P r) = C (1:ℂ) from (map_one _).symm, vector_C]
    simp
  | cons j u ih =>
    have he : globalEuler (∑ i, (X i : P r)^j.val) =
        C (j.val:ℂ) * ∑ i, (X i : P r)^j.val := by
      rw [globalEuler, vector_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx : globalEuler (X i : P r) = C (1:ℂ)*X i := by
        rw [globalEuler, vector_X _ _ _ (Finset.mem_univ _), pow_one, map_one, one_mul]
      simpa only [mul_one] using Euler_pow _ _ hx j.val
    rw [degreeWord_cons, Nat.cast_add]
    exact Euler_mul _ _ _ _ he ih

theorem inWord_Euler (p : ℕ) (u : List ℕ+) :
    globalEuler (inWord r p u) =
      C ((degreeWord u + p*(r+1).choose 2 : ℕ) : ℂ) * inWord r p u := by
  rw [inWord,charged_eq_Delta,Nat.cast_add,Nat.cast_mul]
  exact Euler_mul _ _ _ _ (powerWord_Euler u) (Euler_pow _ _ (Euler_Delta r) p)

theorem detOn_grade (p t : ℕ) (u : List ℕ+) (R : Fin (r+1) → Row) (w : Fin (r+1) → ℕ)
    (hR : ∀ i, RowGrade (R i) (w i))
    (ht : homogeneousComponent t (detOn R (inWord r p u)) ≠ 0) :
    (∑ i, w i) + degreeWord u + p*(r+1).choose 2 = t+(r+1) := by
  by_contra h
  apply ht
  rw [detOn_sum,map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [map_smul]
  suffices homogeneousComponent t (JainA05RowSweep.sweepRows (inWord r p u) (R ∘ σ)) = 0 by
    rw [this,smul_zero]
  refine homogeneousComponent_eq_zero' t _ fun d hd => ?_
  intro he
  have hs := sweep_Euler (fun i => R (σ i)) (fun i => w (σ i)) (fun i => hR (σ i))
    _ (List.nodup_finRange _) _ _ (inWord_Euler (r:=r) p u)
  have hl : (List.finRange (r+1)).toFinset = Finset.univ := by ext i; simp
  rw [globalEuler,hl,Finset.sum_sub_distrib,Equiv.sum_comp σ (fun i => (w i:ℂ)),
    ← Nat.cast_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hc := congrArg (coeff d) hs
  rw [vector_euler_coeff,coeff_C_mul] at hc
  have hv := mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hd) hc
  rw [subsetDegree, ← degree_eq_sum, he] at hv
  apply h
  rw [add_assoc]
  have hx : (((∑ i,w i) + (degreeWord u + p*(r+1).choose 2) : ℕ) : ℂ) =
      ((t+(r+1) : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_add t]
    linear_combination -hv
  exact_mod_cast hx

end FQHEResearch.JainA05RankStability.Exterior
