import FQHEResearch.JainA05RankStabilityReplaceSign
import FQHEResearch.JainA05RankStabilityMultilinear

/-! Paper I, §11. The matrix-unit replacement on the exterior
basis agrees with changing one actual differential row. -/

open Equiv Function
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal

variable {m r : ℕ}

private theorem sorted_replace (S : BlockRows m (r+1)) (a : Fin (r+1)) (i : Fin m)
    (hi : i ∉ S.val.erase (inside S a))
    (T : BlockRows m (r+1)) (ht : T.val = insert i (S.val.erase (inside S a))) :
    ∃ σ : Perm (Fin (r+1)), ∀ b, inside T (σ b) = update (inside S) a i b := by
  let f := update (inside S) a i
  have hm (b) (hb : b ≠ a) : inside S b ∈ S.val.erase (inside S a) :=
    Finset.mem_erase.mpr ⟨(inside S).injective.ne hb,inside_mem S b⟩
  have hs (b) : f b ∈ Set.range (inside T) := by
    rw [inside, Finset.range_orderEmbOfFin, ht, Finset.mem_coe]
    by_cases hb : b = a
    · subst b; simp [f]
    · exact Finset.mem_insert_of_mem (by rw [show f b = inside S b from update_of_ne hb _ _]; exact hm b hb)
  choose g hg using hs
  have hf : Function.Injective f := by
    intro b c h
    by_cases hb : b = a
    · subst b
      by_contra hc
      rw [show f a = i from update_self _ _ _,show f c = inside S c from update_of_ne (Ne.symm hc) _ _] at h
      exact hi (h.symm ▸ hm c (Ne.symm hc))
    by_cases hc : c = a
    · subst c
      rw [show f a = i from update_self _ _ _,show f b = inside S b from update_of_ne hb _ _] at h
      exact False.elim (hi (h ▸ hm b hb))
    rw [show f b = inside S b from update_of_ne hb _ _,show f c = inside S c from update_of_ne hc _ _] at h
    exact (inside S).injective h
  have hgi : Function.Injective g := fun b c h =>
    hf ((hg b).symm.trans ((congrArg (inside T) h).trans (hg c)))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi),hg⟩

theorem detOn_replacement (R : Fin m → Row) (H : P r) (S : BlockRows m (r+1))
    (a : Fin (r+1)) (i : Fin m) :
    detOn (update (R ∘ inside S) a (R i)) H =
      ∑ T, elementary i (inside S a) T S.val • wedgeDet R H T := by
  let j := inside S a
  have hj : j ∈ S.val := inside_mem S a
  have hd : (fun a b : Fin m => LinearOrder.toDecidableEq a b) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  by_cases hi : i ∈ S.val.erase j
  · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
    have hu : i ∈ Set.range (inside S) := by
      rw [inside,Finset.range_orderEmbOfFin]
      exact hm
    obtain ⟨b,rfl⟩ := hu
    have hb : b ≠ a := fun h => hne (congrArg (inside S) h)
    have hz := detOn_duplicate H (update (R ∘ inside S) a (R (inside S b))) b a hb
      (by rw [update_of_ne hb,update_self];rfl)
    rw [hz]
    simp only [elementary,Matrix.of_apply,hd]
    simp [show inside S b ≠ inside S a from hne,hm]
  let T : BlockRows m (r+1) := ⟨insert i (S.val.erase j), by
    rw [Finset.card_insert_of_not_mem hi,Finset.card_erase_add_one hj,S.property]⟩
  obtain ⟨σ,hσ⟩ := sorted_replace S a i hi T rfl
  have he : update (R ∘ inside S) a (R i) = (R ∘ inside T) ∘ σ := by
    funext b
    by_cases hb : b = a
    · subst b
      simp [hσ]
    · simp [hσ,hb]
  rw [he, detOn_perm, parity_replace S T a i hi σ hσ, Finset.sum_eq_single T.val]
  · rw [wedgeDet_apply]
    have ho : i ∉ S.val ∨ i = inside S a := by
      by_cases h : i ∈ S.val
      · exact Or.inr (by by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne,h⟩))
      · exact Or.inl h
    simp only [elementary, Matrix.of_apply, hd]
    rw [if_pos ⟨hj,ho,rfl⟩]
  · intro U _ hU
    simp only [elementary,Matrix.of_apply,hd]
    rw [if_neg (by exact fun h => hU h.2.2),zero_smul]
  · simp

end FQHEResearch.JainA05RankStability.Exterior
