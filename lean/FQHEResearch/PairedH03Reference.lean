import FQHEResearch.PairedH03Representatives
import FQHEResearch.PairedH03ColorSlots

/-! The preferred labeling is fixed by the interpolating nodes. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}


def reference (u : Fin b → Fin a) (S : Finset (Fin b)) : PairVar a b → Fin a × Bool :=
  Sum.elim (fun i => (i,false)) (fun l => (u l,decide (l ∉ S)))

theorem reference_fits {u : Fin b → Fin a} {S : Finset (Fin b)}
    (hs : S.image u = univ.image u) (h₁ : Set.InjOn u S) (h₂ : Set.InjOn u ↑(Sᶜ)) :
    Fits (reference u S) (blueSet a b) (univ.image u) (Sᶜ.image u) := by
  have hb (i) : (slots (reference u S) i false ∩ blueSet a b).card = bit (univ.image u) i := by
    rw [blue_slots,← hs,← count_node h₁]
    congr 1
    ext l
    simp [reference,and_comm]
  have he (i) : (slots (reference u S) i true ∩ blueSet a b).card = bit (Sᶜ.image u) i := by
    rw [blue_slots,← count_node h₂]
    congr 1
    ext l
    simp [reference,and_comm]
  refine ⟨⟨image_mono u (subset_univ _),?_,?_⟩,hb,he⟩
  · intro i
    rw [← card_inter_add_card_sdiff _ (blueSet a b),hb,red_slots]
    have h : (univ.filter fun l => l = i) = {i} := by ext; simp
    simp [reference,h,add_comm]
  intro i
  rw [← card_inter_add_card_sdiff _ (blueSet a b),he,red_slots]
  simp [reference]

theorem Complete.fits {u : Fin b → Fin a} (hu : Complete R u) :
    ∃ (S : Finset (Fin b)) (K L : Finset (Fin a)), Fits (reference u S) (blueSet a b) K L ∧
      min b (a-R) ≤ K.card ∧ K.card + L.card = b := by
  obtain ⟨S,hs,h₁,h₂⟩ := hu.representatives
  refine ⟨S,_,_,reference_fits hs h₁ h₂,hu.2,?_⟩
  rw [← hs,card_image_of_injOn h₁,card_image_of_injOn h₂,card_add_card_compl,Fintype.card_fin]

end FQHEResearch.PairedH03
