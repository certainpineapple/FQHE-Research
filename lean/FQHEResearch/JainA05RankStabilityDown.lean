import FQHEResearch.JainA05RankStabilityLowerRows

/-! Paper I, §11. The ordinary and highest columns in a
descending step with sufficient unused clearing powers. -/

namespace FQHEResearch.JainA05RankStability.Exterior

variable {n c d : ℕ}

private theorem lower_ordinary (p L : ℕ) (j : ℕ+) (b : Fin (2*(n+c)))
    (hb : d+j.val < rowWeight b) (ht : b.val+1 ≠ 2*(n+c)) :
    lowered n c p L (d+j.val) b =
      ∑ a, laurentDown n c p j a b • lowered n c p L d a := by
  have hj : 0 < j.val := j.2
  unfold rowWeight at hb
  let a : Fin (2*(n+c)) := ⟨b.val-j.val, by omega⟩
  have ha : a.val = b.val-j.val := rfl
  rw [Finset.sum_eq_single a]
  · have he : laurentDown n c p j a b = 1 := by
      simp only [laurentDown, Matrix.of_apply,rowWeight,ha]
      split at hb <;> split_ifs <;> first | rfl | omega
    rw [he,one_smul]
    by_cases hx : b.val+1 < n+c
    · rw [if_pos hx] at hb
      rw [lowered, if_pos hx, lowered, if_pos (by omega),
        show b.val-(d+j.val)=a.val-d by omega]
    · rw [if_neg hx] at hb
      rw [lowered,if_neg hx,if_neg ht,lowered,if_neg (by omega),if_neg (by omega),
        show b.val+1-(n+c)-(d+j.val)=a.val+1-(n+c)-d by omega]
  · intro i _ hi
    have hz : laurentDown n c p j i b = 0 := by
      simp only [laurentDown,Matrix.of_apply,rowWeight]
      split_ifs <;> first | rfl | omega
    rw [hz,zero_smul]
  · simp

private theorem lower_top (p L : ℕ) (j : ℕ+) (b : Fin (2*(n+c)))
    (hb : d+j.val < rowWeight b) (ht : b.val+1 = 2*(n+c)) :
    lowered n c p L (d+j.val) b =
      ∑ a, laurentDown n c p j a b • lowered n c p L d a := by
  have hj : 0 < j.val := j.2
  rw [rowWeight, if_neg (by omega), ht] at hb
  let x : Fin (2*(n+c)) := ⟨n+c-1-j.val,by omega⟩
  let y : Fin (2*(n+c)) := ⟨2*(n+c)-1-j.val,by omega⟩
  have hx : x.val = n+c-1-j.val := rfl
  have hy : y.val = 2*(n+c)-1-j.val := rfl
  have h (i) : laurentDown n c p j i b =
      (if i=x then topAmp n p else 0) + (if i=y then -1 else 0) := by
    simp only [laurentDown,Matrix.of_apply,ht,rowWeight,topAmp]
    split_ifs <;> first | omega | simp
  simp only [h,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,neg_smul,one_smul]
  rw [lowered,if_neg (by omega),if_pos ht,lowered,if_pos (by omega),
    lowered,if_neg (by omega),if_neg (by omega),topAt,sub_eq_add_neg,
    show x.val-d=n+c-(d+j.val)-1 by omega,
    show y.val+1-(n+c)-d=n+c-(d+j.val) by omega]

theorem down_shift (p L : ℕ) (j : ℕ+) (b : Fin (2*(n+c))) (hb : d+j.val < rowWeight b) :
    lowered n c p L (d+j.val) b =
      ∑ a, laurentDown n c p j a b • lowered n c p L d a := by
  by_cases ht : b.val+1 = 2*(n+c)
  · exact lower_top p L j b hb ht
  · exact lower_ordinary p L j b hb ht

theorem safe_transfer (p : ℕ) (j : ℕ+) {S T : Finset (Fin (2*(n+c)))}
    (hs : Safe (d+j.val) S) (h : rho (laurentDown n c p j) T S ≠ 0) : Safe d T := by
  intro a ha
  by_contra hf
  apply h
  simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  have hd : (fun a b : Fin (2*(n+c)) => LinearOrder.toDecidableEq a b) =
      instDecidableEqFin (2*(n+c)) := Subsingleton.elim _ _
  simp only [laurentDown, Matrix.of_apply, elementary, hd]
  split
  · rename_i hw
    split_ifs <;> first | rw [mul_zero] | rw [zero_mul] | skip
    all_goals
      rename_i he
      have hk := hs k he.1
      rw [he.2.2] at ha
      rcases Finset.mem_insert.mp ha with h' | h'
      · subst a; omega
      · have hm := hs a (Finset.mem_erase.mp h').2
        omega
  · rw [zero_mul]

end FQHEResearch.JainA05RankStability.Exterior
