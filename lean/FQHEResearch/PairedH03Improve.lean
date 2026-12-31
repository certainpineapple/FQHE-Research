import FQHEResearch.PairedH03Score

/-! The two strict improvements in the lexicographic marking order. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

open Finset

theorem Best.free_zero (H : Best u a T) (r : Fin s) (h : a r ∉ Set.range u)
    (hj : multiplicityAt a (u j) < 2) :
    markValue u (Function.update a r (u j)) T = 0 := by
  by_contra hn
  apply not_lt_of_ge (H.maximal u _ (H.toGood.transfer r hj) hn)
  unfold score
  apply sum_lt_sum
  · intro l _
    have he := mult_move a r (u j) (u l)
    rw [if_neg (show a r ≠ u l from fun he => h ⟨l,he.symm⟩)] at he
    unfold rate
    split_ifs <;> omega
  · refine ⟨j,mem_univ _,?_⟩
    have he := mult_move a r (u j) (u j)
    rw [if_neg (show a r ≠ u j from fun he => h ⟨j,he.symm⟩),if_pos rfl] at he
    unfold rate
    split_ifs <;> omega

theorem Best.split_zero (H : Best u a T) (hij : i ≠ j)
    {r : Fin s} (hr : a r = u i) (hi : multiplicityAt a (u i) = 2)
    (hj : multiplicityAt a (u j) = 0) :
    markValue u (Function.update a r (u j)) T = 0 := by
  by_contra hn
  have hl := H.maximal u _ (H.toGood.transfer r (j:=j) (by omega)) hn
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  let b := Function.update a r (u j)
  obtain ⟨gi,gj⟩ := mult_transfer hr (H.inj.ne hij)
  have hbi : multiplicityAt b (u i) = 1 := by unfold b; omega
  have hbj : multiplicityAt b (u j) = 1 := by unfold b; omega
  have he (l) : rate k (multiplicityAt b (u l)) + (if i = l then 1 else 0) =
      rate k (multiplicityAt a (u l)) + (if j = l then k+1 else 0) := by
    have g := mult_move a r (u j) (u l)
    simp only [hr,H.inj.eq_iff] at g
    change multiplicityAt b (u l) + _ = _ at g
    by_cases hil : i = l
    · subst l
      simp [hi,hbi,hij.symm,rate]
    by_cases hjl : j = l
    · subst l
      simp [hj,hbj,hij,rate]
    rw [if_neg hil,if_neg hjl] at g ⊢
    rw [show multiplicityAt b (u l) = multiplicityAt a (u l) by omega]
  have hm := sum_congr (show (univ : Finset (Fin k)) = univ from rfl) (fun l _ => he l)
  rw [sum_add_distrib,sum_add_distrib] at hm
  simp only [sum_ite_eq,mem_univ,if_true] at hm
  change score u b + 1 = score u a + (k+1) at hm
  change score u b ≤ score u a at hl
  omega

theorem Best.free_dvd (H : Best u a T) (r : Fin s) (h : a r ∉ Set.range u)
    (hj : multiplicityAt a (u j) < 2) : X (a r)-X (u j) ∣ markValue u a T := by
  apply SingleHole.diagonal_dvd
  have hu : collapseAny (u j) (a r) ∘ u = u := by
    funext l
    simp [collapseAny,show u l ≠ a r from fun he => h ⟨l,he⟩]
  have ha : collapseAny (u j) (a r) ∘ a = Function.update a r (u j) := by
    funext l
    by_cases hl : l = r
    · subst l; rw [Function.comp_apply,Function.update_self]; simp [collapseAny]
    have hn : a l ≠ a r := by
      intro he
      have hg := Finset.card_le_one.mp (H.free _ h)
      exact hl (hg l (by simp [he]) r (by simp))
    rw [Function.comp_apply,Function.update_of_ne hl]; simp [collapseAny,hn]
  rw [mark_map,hu,ha,H.free_zero r h hj]

end FQHEResearch.PairedH03
