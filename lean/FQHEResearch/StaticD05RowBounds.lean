import FQHEResearch.StaticD05Rows

/-! Analysis and synthesis on one actual pair channel. The target
projection is taken on the outgoing polynomial, so the estimates
remain valid even when the contact has a nontrivial kernel. -/

namespace FQHEResearch.StaticD05.Four
open scoped ComplexInnerProductSpace
open StaticD03.Plane
noncomputable section

variable {M B j : ℕ} {e : Fin 6} {L : Read} {x : P 4} {F : Wave 4}

theorem row_separated (h : Reads e j L) (G : Incident e → Wave 4)
    (hg : ∀ i, G i ∈ Lifts (M+1) 0)
    (hw : ∀ i, window (M+1) (B+1) i.val (G i) = G i) :
    Separated (error (B+j) (M+j)) (fun i => tensor (M+j) (L (G i))) := by
  have hb (i : Incident e) : Band i.val (B+j) (L (G i)) := by
    have ht := slice_band i.val (B+j) (h (hg i)).1
    rwa [← (h (hg i)).2 i B,hw i] at ht
  exact fun i k hik => band_overlap (Subtype.val_injective.ne hik) (hb i) (hb k) le_rfl

theorem row_pairing (h : Reads e j L) (hf : F ∈ Lifts (M+1) x)
    (i : Incident e) {G : Wave 4} (hg : G ∈ Lifts (M+1) 0)
    (hw : window (M+1) (B+1) i.val G = G) :
    ⟪tensor (M+j) (L G), tensor (M+j) (L F)⟫ =
      ⟪tensor (M+j) (L G), tensor (M+j) (L (window (M+1) (B+1) i.val F))⟫ := by
  have he := slice_adjoint i.val (B+j) (h hg).1 (h hf).1
  rwa [← (h hg).2 i B,← (h hf).2 i B,hw] at he

theorem row_analysis (h : Reads e j L) (hj : j ≤ 5) (hf : F ∈ Lifts (M+1) 0) :
    (∑ i : Incident e, ‖tensor (M+j) (L (window (M+1) (B+1) i.val F))‖^2) ≤
      (1 + loss (M+1) (B+1)) * ‖tensor (M+j) (L F)‖^2 := by
  let G := fun i : Incident e => window (M+1) (B+1) i.val F
  have hg (i) : G i ∈ Lifts (M+1) 0 := window_lifts _ _ hf
  have hw (i : Incident e) : window (M+1) (B+1) i.val (G i) = G i := window_twice _ _ hf
  have he := analysis_bound (error_nonneg _ _) (row_separated h G hg hw)
    (fun i => row_pairing h hf i (hg i) (hw i))
  exact he.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (estimate_loss (d := M+j) (D := B+j) (M := M+1) (B := B+1) e (by omega) (by omega)) _) (sq_nonneg _))

theorem row_synthesis (h : Reads e j L) (hj : j ≤ 5) (hf : F ∈ Lifts (M+1) 0)
    (hs : Synthesized (M+1) (B+1) e F) :
    (1 - loss (M+1) (B+1)) * ‖tensor (M+j) (L F)‖^2 ≤
      ∑ i : Incident e, ‖tensor (M+j) (L (window (M+1) (B+1) i.val F))‖^2 := by
  obtain ⟨G,hg,hw,rfl⟩ := hs
  have he := synthesis_bound (error_nonneg _ _) (row_separated h G hg hw)
    (by rw [map_sum,map_sum] : (∑ i, tensor (M+j) (L (G i))) =
      tensor (M+j) (L (∑ i, G i))) (fun i => row_pairing h hf i (hg i) (hw i))
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (estimate_loss (d := M+j) (D := B+j) (M := M+1) (B := B+1) e (by omega) (by omega)) _) (sq_nonneg _)) he

end
end FQHEResearch.StaticD05.Four
