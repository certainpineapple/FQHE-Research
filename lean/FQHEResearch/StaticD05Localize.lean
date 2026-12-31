import FQHEResearch.StaticD05CutMinimum

/-! Compress one trial lift at a time. The local interpolation result
is needed here even before the global inverse is constructed. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03 StaticD03.Plane
noncomputable section

variable {p M : ℕ} {x : P 4} {F : Wave 4}

theorem local_trial (hp : p = 1 ∨ p = 2) (t : Fin 7) (hF : F ∈ Lifts (M+1) x)
    (Y : Fin 6 → Wave 4) (hY : ∀ e, Y e ∈ Lifts (M+1) x)
    (hw : ∀ e, Inside t e → window (M+1) (buffer p+1) t (Y e) =
      window (M+1) (buffer p+1) t F) :
    piece p M x t ≤ ∑ e, if Inside t e then cost p M e (Y e) else 0 := by
  have h (s : Pattern 4) : ∃ g, Relative 4 (M+1+bars s) g ∧
      (s = (fun _ => false) → g = x) ∧
      ∀ e, Inside t e → line e^(p+3) ∣ Y e s-g := by
    by_cases hs : s = (fun _ => false)
    · subst s
      exact ⟨_,hF.2 _,fun _ => hF.1,fun e _ => by rw [hF.1,(hY e).1]; simp⟩
    have hlocal : LocalJets (p+3) (buffer p+2) (fun e => Y e s) t := by
      refine ⟨F s,fun e he => ⟨_,window_deep (hY e) hF (hw e he) s,?_⟩⟩
      simp
    obtain ⟨u,hu⟩ := local_at (by unfold buffer; omega) hlocal
    exact ⟨_,center_relative 0 u (M+1+bars s),fun he => (hs he).elim,
      fun e he => project_congr 0 ((hY e).2 s)
        (relative_difference_pow (ends e).1 (ends e).2 (p+3)) (hu e he)⟩
  choose G hg hx he using h
  have hG : G ∈ Lifts (M+1) x := ⟨hx _ rfl,hg⟩
  apply le_trans (minimum_le (q := part p M t) (fun _ _ => part_pos _ _ _ _) hG)
  apply Finset.sum_le_sum
  intro e _
  split_ifs with hi
  · exact (cost_congr (F := Y e) (G := G) hp (fun s => he s e hi) M).ge
  · exact le_rfl

theorem local_bound (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x) (hs : Physical p x)
    (hF : F ∈ Lifts (M+1) x) (t : Fin 7) :
    piece p M x t ≤ ∑ e, if Inside t e then
      cost p M e (window (M+1) (buffer p+1) t (F - base p e x)) else 0 := by
  let W := window (M+1) (buffer p+1) t
  let Y := fun e => base p e x + W (F-base p e x)
  have hY (e) : Y e ∈ Lifts (M+1) x :=
    lifts_add (base_lift hx _ _) (window_lifts _ _ (lifts_diff hF (base_lift hx _ _)))
  have hw (e) (_ : Inside t e) : W (Y e) = W F := by
    have ht : W (W (F-base p e x)) = W (F-base p e x) :=
      window_twice _ _ (lifts_diff hF (base_lift hx _ _))
    dsimp only [Y]
    rw [map_add,ht,map_sub,add_comm,sub_add_cancel]
  apply le_trans (local_trial hp t hF Y hY hw)
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact (plus_null (base_null hp hs e)).le
  · exact le_rfl

theorem lower_comparison (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x)
    (hs : Physical p x) :
    (∑ t, piece p M x t) ≤ (1 + loss (M+1) (buffer p+1)) * whole p M x := by
  have hpos : 0 < 1 + loss (M+1) (buffer p+1) :=
    add_pos_of_pos_of_nonneg one_pos (loss_nonneg _ _)
  rw [← div_le_iff₀' hpos]
  apply le_minimum ⟨_,lowest_mem hx⟩
  intro F hF
  rw [div_le_iff₀' hpos,total,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun t _ => local_bound hp hx hs hF t)
  rw [regroup]
  apply Finset.sum_le_sum
  intro e _
  have h := cost_analysis p (buffer p) e (lifts_diff hF (base_lift hx p e))
  rwa [minus_null (base_null hp hs e)] at h

end
end FQHEResearch.StaticD05.Four
