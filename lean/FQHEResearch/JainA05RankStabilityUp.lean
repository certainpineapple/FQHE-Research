import FQHEResearch.JainA05RankStabilityShiftRows

/-! Paper I, §11. Positive shifts are exact below the last
row, where neither boundary term can be reached. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal

variable {n p r : ℕ}

noncomputable def base (n p : ℕ) : Fin (2*n) → Row := clearedPair p (2*n-1) 0

theorem base_grade (n p : ℕ) (i : Fin (2*n)) : RowGrade (base n p i) (rowWeight i) :=
  clearedPair_grade _ _ _ i

theorem up_weight (n : ℕ) (j : ℕ+) (a b : Fin (2*n)) (h : up n j a b ≠ 0) :
    rowWeight a = rowWeight b + j.val := by
  simp only [up,Matrix.of_apply] at h
  split at h
  · rename_i he
    exact he.1.symm
  · exact False.elim (h rfl)

theorem up_shift (p : ℕ) (j : ℕ+) (b : Fin (2*n)) (hb : rowWeight b + j.val < n) :
    shift j.val (base n p b) = ∑ a, up n j a b • base n p a := by
  unfold rowWeight at hb
  let a : Fin (2*n) := ⟨b.val+j.val,by split at hb <;> omega⟩
  have ha : a.val = b.val+j.val := rfl
  rw [Finset.sum_eq_single a]
  · have h : up n j a b = 1 := by
      simp only [up,Matrix.of_apply,rowWeight,ha]
      split at hb <;> split_ifs <;> first | rfl | omega
    rw [h,one_smul]
    by_cases he : b.val+1 < n
    · rw [if_pos he] at hb
      simp only [base,clearedPair,if_pos he, if_pos (by omega : b.val+j.val+1 < n), ha]
      rw [shift_e]
    · rw [if_neg he] at hb
      simp only [base,clearedPair,if_neg he,if_neg (by omega : ¬a.val+1 < n),
        if_neg (by omega : b.val+1 ≠ 2*n),if_neg (by omega : a.val+1 ≠ 2*n)]
      rw [shift_d, show b.val+1-n+j.val = a.val+1-n by omega]
  · intro c _ hc
    have h : up n j c b = 0 := by
      simp only [up,Matrix.of_apply,rowWeight]
      split_ifs <;> first | rfl | omega
    rw [h,zero_smul]
  · simp

theorem weight_inside (S : BlockRows (2*n) (r+1)) :
    weight rowWeight S.val = ∑ i, rowWeight (inside S i) := by
  simpa only [Finset.map_orderEmbOfFin_univ] using
    Finset.sum_map Finset.univ (S.val.orderEmbOfFin S.property).toEmbedding rowWeight

theorem wedge_in_grade (p t : ℕ) (u : List ℕ+) (S : Finset (Fin (2*n)))
    (h : homogeneousComponent t (wedgeDet (base n p) (inWord r p u) S) ≠ 0) :
    weight rowWeight S + degreeWord u + p*(r+1).choose 2 = t+(r+1) := by
  by_cases hc : S.card = r+1
  · let T : BlockRows (2*n) (r+1) := ⟨S,hc⟩
    rw [show weight rowWeight S = _ from weight_inside T]
    rw [wedgeDet,dif_pos hc] at h
    exact detOn_grade p t u _ (rowWeight ∘ inside T) (fun i => base_grade n p _) h
  · simp [wedgeDet,hc] at h

end FQHEResearch.JainA05RankStability.Exterior
