import FQHEResearch.StaticD06Base
import FQHEResearch.StaticD06Congruence

/-! Projecting a full trial onto each cut after subtracting the
edgewise minimizers. The incoming windows remain compatible. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

variable {p M : ℕ} {x : P 4} {F : Wave 4} {Y : Edge → Wave 4}

theorem local_trial (t : Fin 7) (hF : F ∈ Lifts M x)
    (Y : Fin 6 → Wave 4) (hY : ∀ e, Y e ∈ Lifts M x)
    (hw : ∀ e, Inside t e → window M (cutoff p) t (Y e) =
      window M (cutoff p) t F) :
    cutGap p M x t ≤ ∑ e, if Inside t e then edgeGap p M x e (Y e) else 0 := by
  have h (s : Pattern 4) : ∃ g, Relative 4 (M+bars s) g ∧
      (s = (fun _ => false) → g = x) ∧
      ∀ e, Inside t e → line e^(p+3) ∣ Y e s-g := by
    by_cases hs : s = (fun _ => false)
    · subst s
      exact ⟨_,hF.2 _,fun _ => hF.1,fun e _ => by rw [hF.1,(hY e).1]; simp⟩
    have hlocal : LocalJets (p+3) (cutoff p+1) (fun e => Y e s) t := by
      refine ⟨F s,fun e he => ⟨_,window_deep (hY e) hF (hw e he) s,?_⟩⟩
      simp
    obtain ⟨u,hu⟩ := local_at (by unfold cutoff; omega) hlocal
    exact ⟨_,center_relative 0 u (M+bars s),fun he => (hs he).elim,
      fun e he => project_congr 0 ((hY e).2 s)
        (relative_difference_pow (ends e).1 (ends e).2 (p+3)) (hu e he)⟩
  choose G hg hx he using h
  have hG : G ∈ Lifts M x := ⟨hx _ rfl,hg⟩
  apply le_trans (minimum_le (q := partGap p M x t) (fun _ h => partGap_nonneg h p t) hG)
  apply Finset.sum_le_sum
  intro e _
  split_ifs with hi
  · rw [edgeGap,edgeGap,contact_congr (F := Y e) (G := G) (fun s => he s e hi) M]
  · exact le_rfl

theorem local_bound (hy : ∀ e, Optimal p M x e (Y e)) (hf : F ∈ Lifts M x) (t : Fin 7) :
    cutGap p M x t ≤ ∑ e, if Inside t e then
      oscillatorContact p M e (window M (cutoff p) t (F-Y e)) else 0 := by
  let W := window M (cutoff p) t
  let G := fun e => Y e + W (F-Y e)
  have hd (e) := lifts_diff hf (hy e).1
  have hg (e) : G e ∈ Lifts M x := lifts_add (hy e).1 (window_lifts _ _ (hd e))
  have hw (e) (_ : Inside t e) : W (G e) = W F := by
    have ht : W (W (F-Y e)) = W (F-Y e) := window_twice _ _ (hd e)
    dsimp only [G]
    rw [map_add,ht,map_sub,add_comm,sub_add_cancel]
  apply le_trans (local_trial (p := p) t hf G hg hw)
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact ((hy e).plus (window_lifts _ _ (hd e))).le
  · exact le_rfl

theorem lower_comparison (hm : p ≤ M) (hx : Relative 4 M x) (hy : ∀ e, Optimal p M x e (Y e)) :
    (∑ t, cutGap p M x t) ≤ (1 + rate p M) * fullGap p M x := by
  have hpos := add_pos_of_pos_of_nonneg one_pos (rate_nonneg p M)
  rw [← div_le_iff₀' hpos]
  apply le_minimum ⟨_,lowest_mem hx⟩
  intro G hg
  rw [div_le_iff₀' hpos,totalGap,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun t _ => local_bound hy hg t)
  rw [regroup]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := contact_analysis hm e (lifts_diff hg (hy e).1)
  rwa [(hy e).minus hg] at h

end
end FQHEResearch.StaticD06
