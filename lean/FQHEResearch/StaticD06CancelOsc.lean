import FQHEResearch.StaticD06Connected

/-! The exact inclusion-exclusion identity and its restriction to
the three disjoint-pair cuts. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

variable {p M : ℕ} {x : P 4}

theorem cancel_osc (hx : Relative 4 M x) (p : ℕ) :
    oscConnected p M x - (cutGap p M x 4 + cutGap p M x 5 + cutGap p M x 6) =
    fullGap p M x - ∑ t, cutGap p M x t := by
  let A := fun t => oscCut p M x t
  let E := fun e => singleValue p M e x
  let S := fun t => ∑ e, if Inside t e then E e else 0
  have hc : ∀ e, ((if Inside 0 e then 1 else 0) + (if Inside 1 e then 1 else 0) +
      (if Inside 2 e then 1 else 0) + (if Inside 3 e then 1 else 0) : ℕ) = 2 := by decide
  have ht : S 0 + S 1 + S 2 + S 3 = 2 * ∑ e, E e := by
    unfold S
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have h := hc e
    split_ifs at h ⊢ <;> first | contradiction | omega | ring
  have h₁ : (∑ t : Fin 7, if t.val < 4 then A t else 0) =
      A 0 + (A 1 + (A 2 + A 3)) := by
    simp (config := {decide := true}) only [Fin.sum_univ_succ,Fin.sum_univ_zero,ite_true,ite_false,add_zero]
    rfl
  have h₂ (g : Fin 7 → ℝ) : (∑ t, g t) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  simp only [cutGap_eq hx,fullGap_eq hx]
  change oscFull p M x - (∑ t : Fin 7, if t.val < 4 then A t else 0) + (∑ e, E e) -
    (A 4 - S 4 + (A 5 - S 5) + (A 6 - S 6)) =
    oscFull p M x - (∑ e, E e) - ∑ t, (A t - S t)
  rw [h₁,h₂]
  linarith only [ht]

theorem sum_matching (t : I) (Q : Edge → ℝ) :
    (∑ e, if Inside (matchingCut t) e then Q e else 0) = Q (left t) + Q (right t) := by
  have h : left t ≠ right t := by
    intro h
    have he := congrArg Fin.val h
    simp only [left,right] at he
    omega
  have hs : Finset.univ.filter (Inside (matchingCut t)) = {left t,right t} := by
    ext e
    simp [matching_incident]
  rw [← Finset.sum_filter,hs,Finset.sum_pair h]

theorem matching_gap (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p x) (hx : Relative 4 M x)
    (t : I) : cutGap p M x (matchingCut t) = gridExtra p M x t := by
  have he : oscPart p M (matchingCut t) = Choice.both.energy p M t :=
    funext fun F => sum_matching t (fun e => oscillatorContact p M e F)
  rw [cutGap_eq hx,sum_matching t (fun e => singleValue p M e x),oscCut,he,← sub_sub]
  exact matching_value hp hm hs hx t

theorem connected_difference (hp : 3 ≤ p) (hm : cutoff p ≤ M)
    (hs : Physical p x) (hx : Relative 4 M x) :
    oscConnected p M x - separated p M x = fullGap p M x - ∑ t, cutGap p M x t := by
  have h : p ≤ M := by unfold cutoff at hm; omega
  rw [← cancel_osc hx,← sum_gridExtra hm]
  simp only [← matching_gap hp h hs hx,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

end
end FQHEResearch.StaticD06
