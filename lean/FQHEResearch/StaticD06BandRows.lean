import FQHEResearch.StaticD05Assemble
import FQHEResearch.StaticD06Carry

/-! Analysis and synthesis on one actual pair channel. The target
projection is taken on the outgoing polynomial, so the estimates
remain valid even when the contact has a nontrivial kernel. -/

namespace FQHEResearch.StaticD06
open scoped ComplexInnerProductSpace
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

variable {M B d D m : ℕ} {e : Fin 6} {L : Read} {x : P 4} {F : Wave 4}

theorem carry_separated (h : Carries e M B d D L) (G : Incident e → Wave 4)
    (hg : ∀ i, G i ∈ Lifts M 0)
    (hw : ∀ i, window M B i.val (G i) = G i) :
    Separated (error D d) (fun i => tensor d (L (G i))) := by
  have hb (i : Incident e) : Four.Band i.val D (L (G i)) := by
    have ht := slice_band i.val D (h (hg i)).1
    rwa [← (h (hg i)).2 i,hw i] at ht
  exact fun i k hik => band_overlap (Subtype.val_injective.ne hik) (hb i) (hb k) le_rfl

theorem carry_pairing (h : Carries e M B d D L) (hf : F ∈ Lifts M x)
    (i : Incident e) {G : Wave 4} (hg : G ∈ Lifts M 0)
    (hw : window M B i.val G = G) :
    ⟪tensor d (L G), tensor d (L F)⟫ =
      ⟪tensor d (L G), tensor d (L (window M B i.val F))⟫ := by
  have he := slice_adjoint i.val D (h hg).1 (h hf).1
  rwa [← (h hg).2 i,← (h hf).2 i,hw] at he

theorem carry_analysis (h : Carries e M B d D L) (hd : m-3 ≤ d) (hD : D ≤ B+4) (hf : F ∈ Lifts M 0) :
    (∑ i : Incident e, ‖tensor d (L (window M B i.val F))‖^2) ≤
      (1 + loss m B) * ‖tensor d (L F)‖^2 := by
  let G := fun i : Incident e => window M B i.val F
  have hg (i) : G i ∈ Lifts M 0 := window_lifts _ _ hf
  have hw (i : Incident e) : window M B i.val (G i) = G i := window_twice _ _ hf
  have he := analysis_bound (error_nonneg _ _) (carry_separated h G hg hw)
    (fun i => carry_pairing h hf i (hg i) (hw i))
  exact he.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (estimate_loss (M := m) (B := B) e hd hD) _) (sq_nonneg _))

theorem carry_synthesis (h : Carries e M B d D L) (hd : m-3 ≤ d) (hD : D ≤ B+4) (hf : F ∈ Lifts M 0)
    (hs : Synthesized M B e F) :
    (1 - loss m B) * ‖tensor d (L F)‖^2 ≤
      ∑ i : Incident e, ‖tensor d (L (window M B i.val F))‖^2 := by
  obtain ⟨G,hg,hw,rfl⟩ := hs
  have he := synthesis_bound (error_nonneg _ _) (carry_separated h G hg hw)
    (by rw [map_sum,map_sum] : (∑ i, tensor d (L (G i))) =
      tensor d (L (∑ i, G i))) (fun i => carry_pairing h hf i (hg i) (hw i))
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (estimate_loss (M := m) (B := B) e hd hD) _) (sq_nonneg _)) he

end
end FQHEResearch.StaticD06
