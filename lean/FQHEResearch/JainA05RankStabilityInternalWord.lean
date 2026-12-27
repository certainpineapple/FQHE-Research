import FQHEResearch.JainA05RankStabilityUp

/-! Paper I, §11. The t-component of every actual internal
power-word action equals the finite exterior matrix formula. -/

open MvPolynomial Matrix
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

variable {n r p t : ℕ}

noncomputable def projectIn (n r p t : ℕ) (u : List ℕ+) (S : Finset (Fin (2*n))) : P r :=
  homogeneousComponent t (wedgeDet (base n p) (inWord r p u) S)

theorem projectIn_step (hn : t+(r+1)-p*(r+1).choose 2 < n) (u : List ℕ+) (j : ℕ+)
    (S : Finset (Fin (2*n))) :
    projectIn n r p t (u++[j]) S =
      ∑ T, rho (up n j) T S • projectIn n r p t u T := by
  by_cases hc : S.card = r+1
  · by_cases hl : weight rowWeight S + j.val < n
    · let B : BlockRows (2*n) (r+1) := ⟨S,hc⟩
      have he (i) (hi : i ∈ B.val) :
          shift j.val (base n p i) = ∑ a, up n j a i • base n p a := by
        apply up_shift
        have h : rowWeight i ≤ weight rowWeight S :=
          Finset.single_le_sum (f := rowWeight) (fun _ _ => Nat.zero_le _) (show i ∈ S from hi)
        omega
      have hu : inWord r p (u++[j]) = (∑ i, (X i : P r)^j.val) * inWord r p u := by
        rw [inWord,powerWord_snoc,mul_assoc]
        rfl
      change homogeneousComponent t (wedgeDet _ _ B.val) = _
      rw [wedgeDet_apply, hu, detOn_positive]
      have hs := detOn_rho (base n p) (inWord r p u) B (up n j) (shift j.val ∘ base n p) he
      simp only [Function.comp_apply] at hs ⊢
      rw [hs,map_sum]
      exact Finset.sum_congr rfl fun T _ => map_smul _ _ _
    · have hz : projectIn n r p t (u++[j]) S = 0 := by
        by_contra hnot
        have he := wedge_in_grade p t (r:=r) (u++[j]) S hnot
        rw [degreeWord_snoc] at he
        omega
      rw [hz]
      symm
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases he : rho (up n j) T S = 0
      · rw [he,zero_smul]
      have hw := rho_weight rowWeight _ j.val (up_weight n j) he
      have ht : projectIn n r p t u T = 0 := by
        by_contra hnot
        have ha := wedge_in_grade p t (r:=r) u T hnot
        omega
      rw [ht,smul_zero]
  · have hz : projectIn n r p t (u++[j]) S = 0 := by simp [projectIn,wedgeDet,hc]
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases he : rho (up n j) T S = 0
    · rw [he,zero_smul]
    have ht : T.card ≠ r+1 := fun h => hc ((rho_card _ he).symm.trans h)
    simp [projectIn,wedgeDet,ht]

theorem projectIn_word (hn : t+(r+1)-p*(r+1).choose 2 < n) (u : List ℕ+)
    (S : Finset (Fin (2*n))) :
    projectIn n r p t u S =
      ∑ T, word (up n) u T S • internal n r p t T := by
  induction u using List.reverseRecOn generalizing S with
  | nil =>
    simp only [word,List.map_nil,List.prod_nil,Matrix.one_apply,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases hc : S.card = r+1
    · simp only [projectIn,wedgeDet,internal,dif_pos hc,inWord,powerWord,List.map_nil,
        List.prod_nil, one_mul]
      rfl
    · simp [projectIn,wedgeDet,internal,hc]
  | append_singleton u j ih =>
    rw [projectIn_step hn,word_snoc]
    simp only [ih,Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun B _ => by
      rw [smul_smul,mul_comm]

end FQHEResearch.JainA05RankStability.Exterior
