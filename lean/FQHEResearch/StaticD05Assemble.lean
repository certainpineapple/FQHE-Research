import FQHEResearch.StaticD05CutMinimum

/-! Lift arbitrary local trials back to a single global competitor.
Only the high cyclotron parts need be glued. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03 StaticD03.Plane
noncomputable section

variable {p M B : ℕ} {x : P 4} {F : Wave 4} {e : Fin 6}

theorem slice_norm {d : ℕ} {f : P 4} (h : Relative 4 d f) (t : Fin 7) (D : ℕ) :
    ‖tensor d (slice t d D f)‖ ≤ ‖tensor d f‖ := by
  have ha := slice_adjoint t D (slice_relative t D h).1 h
  rw [slice_twice _ _ h] at ha
  have hn := norm_inner_le_norm (𝕜 := ℂ) (tensor d (slice t d D f)) (tensor d f)
  rw [ha] at hn
  have hr : ‖tensor d (slice t d D f)‖^2 ≤ ‖tensor d (slice t d D f)‖ * ‖tensor d f‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (Complex.re_le_norm _).trans hn
  nlinarith [norm_nonneg (tensor d f)]

theorem cost_project (p B : ℕ) (hF : F ∈ Lifts (M+1) x) (i : Incident e) :
    cost p M e (window (M+1) (B+1) i.val F) ≤ cost p M e F := by
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ _ _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := grade_row p e a.1 a.2 hF
  rw [output,LinearMap.comp_apply,h.2 i B]
  exact slice_norm h.1 _ _

theorem edge_inverse (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x) (hs : Physical p x)
    (hb : loss (M+1) (B+1) < 1) (Y : Fin 7 → Wave 4) (hY : ∀ t, Y t ∈ Lifts (M+1) x)
    (e : Fin 6) :
    ∃ G ∈ Lifts (M+1) x,
      (∀ i : Incident e, window (M+1) (B+1) i.val G = window (M+1) (B+1) i.val (Y i.val)) ∧
      (1-loss (M+1) (B+1)) * cost p M e G ≤ ∑ i : Incident e, cost p M e (Y i.val) := by
  have h0 := base_lift hx p e
  have hn := base_null hp hs e
  obtain ⟨G,hG,hg,he⟩ := realize (e := e) hb (fun i => Y i.val - base p e x)
    (fun i => lifts_diff (hY _) h0)
  refine ⟨_,lifts_add h0 hG,?_,?_⟩
  · intro i
    rw [map_add,he i,map_sub,add_comm,sub_add_cancel]
  · rw [plus_null hn]
    apply (cost_synthesis p hG hg).trans
    apply Finset.sum_le_sum
    intro i _
    rw [he i]
    exact (cost_project p B (lifts_diff (hY i.val) h0) i).trans (minus_null hn).le

theorem assemble (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x) (hs : Physical p x)
    (hb : loss (M+1) (buffer p+1) < 1)
    (Y : Fin 7 → Wave 4) (hY : ∀ t, Y t ∈ Lifts (M+1) x) :
    (1-loss (M+1) (buffer p+1)) * whole p M x ≤ ∑ t, part p M t (Y t) := by
  choose G hG hw hc using edge_inverse hp hx hs hb Y hY
  have hlocal : TestCuts (p+3) G := by
    intro t s _
    refine ⟨Y t s,fun e he => ⟨G e s - Y t s,?_,by simp⟩⟩
    rw [show 3*(p+3)-1 = buffer p+1+1 by unfold buffer; omega]
    exact window_deep (hG e) (hY t) (hw e ⟨t,he⟩) s
  obtain ⟨Z,hZ,hz⟩ := (splice_iff hG).mpr hlocal
  apply le_trans (mul_le_mul_of_nonneg_left
    (minimum_le (q := total p M) (fun _ _ => total_pos _ _ _) hZ) (sub_nonneg.mpr hb.le))
  unfold part total
  rw [regroup,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← cost_congr (F := G e) (G := Z) hp (hz e) M]
  exact hc e

end
end FQHEResearch.StaticD05.Four
