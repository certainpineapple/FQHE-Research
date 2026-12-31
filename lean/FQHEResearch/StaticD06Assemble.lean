import FQHEResearch.StaticD06Localize
import FQHEResearch.StaticD05Comparison

/-! Reconstruct a global trial from seven independent cut trials.
Synthesis acts on the differences from the single-edge optima. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

variable {p M : ℕ} {x : P 4} {F : Wave 4} {e : Edge}

theorem edge_inverse (hm : p ≤ M) (h : Optimal p M x e F) (hb : loss M (cutoff p) < 1)
    (Y : Fin 7 → Wave 4) (hy : ∀ t, Y t ∈ Lifts M x) :
    ∃ G ∈ Lifts M x,
      (∀ i : Incident e, window M (cutoff p) i.val G = window M (cutoff p) i.val (Y i.val)) ∧
      (1-rate p M) * edgeGap p M x e G ≤ ∑ i : Incident e, edgeGap p M x e (Y i.val) := by
  obtain ⟨G,hG,hg,he⟩ := Four.realize (e := e) hb (fun i => Y i.val-F)
    (fun i => lifts_diff (hy _) h.1)
  refine ⟨_,lifts_add h.1 hG,?_,?_⟩
  · intro i
    rw [map_add,he i,map_sub,add_comm,sub_add_cancel]
  · rw [h.plus hG]
    apply (contact_synthesis hm hG hg).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [he i]
    exact (contact_project hm (lifts_diff (hy _) h.1) i).trans_eq (h.minus (hy _))

theorem assemble (hm : p ≤ M) {A : Edge → Wave 4} (ha : ∀ e, Optimal p M x e (A e))
    (hb : loss M (cutoff p) < 1) (hr : rate p M < 1)
    (Y : Fin 7 → Wave 4) (hy : ∀ t, Y t ∈ Lifts M x) :
    (1-rate p M) * fullGap p M x ≤ ∑ t, partGap p M x t (Y t) := by
  choose G hG hw hc using fun e => edge_inverse hm (ha e) hb Y hy
  have hlocal : TestCuts (p+3) G := by
    intro t s _
    refine ⟨Y t s,fun e he => ⟨G e s - Y t s,?_,by simp⟩⟩
    rw [show 3*(p+3)-1 = cutoff p+1 by unfold cutoff; omega]
    exact window_deep (hG e) (hy t) (hw e ⟨t,he⟩) s
  obtain ⟨Z,hZ,hz⟩ := (splice_iff hG).mpr hlocal
  apply le_trans (mul_le_mul_of_nonneg_left
    (minimum_le (q := totalGap p M x) (fun _ h => totalGap_nonneg h p) hZ) (sub_nonneg.mpr hr.le))
  unfold partGap totalGap
  rw [regroup,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have he : edgeGap p M x e Z = edgeGap p M x e (G e) := by
    rw [edgeGap,edgeGap,contact_congr (F := G e) (G := Z) (hz e) M]
  rw [he]
  exact hc e

theorem upper_comparison (hm : p ≤ M) (hx : Relative 4 M x)
    {A : Edge → Wave 4} (ha : ∀ e, Optimal p M x e (A e))
    (hb : loss M (cutoff p) < 1) (hr : rate p M < 1) :
    (1-rate p M) * fullGap p M x ≤ ∑ t, cutGap p M x t :=
  le_sum_minima (partGap p M x) ⟨_,lowest_mem hx⟩ _ _ (assemble hm ha hb hr)

end
end FQHEResearch.StaticD06
