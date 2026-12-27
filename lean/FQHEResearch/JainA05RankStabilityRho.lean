import FQHEResearch.JainA05RankStabilityReplace

/-! Paper I, §11. The actual sum of single-row substitutions is
the matrix ρ acting on exterior coordinates. -/

open Matrix Function
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal

variable {m r : ℕ}

theorem detOn_rho (R : Fin m → Row) (H : P r) (S : BlockRows m (r+1))
    (A : Matrix (Fin m) (Fin m) ℂ) (F : Fin m → Row)
    (hF : ∀ j ∈ S.val, F j = ∑ i, A i j • R i) :
    (∑ a, detOn (update (R ∘ inside S) a (F (inside S a))) H) =
      ∑ T, rho A T S.val • wedgeDet R H T := by
  have he (a) : detOn (update (R ∘ inside S) a (F (inside S a))) H =
      ∑ i, A i (inside S a) • ∑ T, elementary i (inside S a) T S.val • wedgeDet R H T := by
    rw [hF _ (inside_mem S a), detOn_update_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (detOn_replacement R H S a i)
  simp only [he]
  rw [Finset.sum_comm]
  simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_of_injective (inside S) (inside S).injective _ _ ?_ ?_
  · intro j hj
    rw [inside,Finset.range_orderEmbOfFin,Finset.mem_coe] at hj
    have hd : (fun a b : Fin m => LinearOrder.toDecidableEq a b) = instDecidableEqFin m :=
      Subsingleton.elim _ _
    simp only [elementary,Matrix.of_apply,hd]
    simp [hj]
  · intro j
    simp only [Finset.smul_sum, smul_smul]

theorem rho_card (A : Matrix (Fin m) (Fin m) ℂ) {T S : Finset (Fin m)}
    (h : rho A T S ≠ 0) : T.card = S.card := by
  by_contra he
  apply h
  simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [show elementary i j T S = 0 by
    by_contra h'
    exact he (elementary_card h'), mul_zero]

end FQHEResearch.JainA05RankStability.Exterior
