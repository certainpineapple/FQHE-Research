import FQHEResearch.PairedH03Population
import FQHEResearch.ChargedB03PlacementExt

/-! Interpolate blue variables one by one. Prefer unused centers until
only R of them remain. Then use any center with an available place. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open SingleHole JainA02CompactEq14 JainA02GroupingShiftBridge

def Complete (R : ℕ) (u : Fin b → Fin a) : Prop :=
  (∀ i, marks u univ i ≤ 2) ∧ min b (a-R) ≤ (univ.image u).card

variable {Q : RPoly a b} {u : Fin b → Fin a} {S : Finset (Fin b)} {i : Fin b}

theorem extend_node (hi : i ∉ S) (x : Fin a) (Q : RPoly a b) :
    rename (collapseAny (Sum.inl x) (Sum.inr i)) (rename (partialPlace u S) Q) =
      rename (partialPlace (Function.update u i x) (insert i S)) Q := by
  rw [rename_rename,partial_extend u hi]

theorem next_node (hd : ∀ i, degreeOf (.inr i) Q ≤ R) (hi : i ∉ S)
    (hn : rename (partialPlace u S) Q ≠ 0) {A : Finset (Fin a)} (hA : R < A.card) :
    ∃ x ∈ A, rename (partialPlace (Function.update u i x) (insert i S)) Q ≠ 0 := by
  classical
  refine Classical.byContradiction (fun h => hn ?_)
  let e : Fin a ↪ Fin a ⊕ Fin b := ⟨Sum.inl,Sum.inl_injective⟩
  apply nodes_ext (S:=A.map e) (b:=Sum.inr i)
  · simp [e]
  · rw [card_map]
    exact ((partial_degree Q u hi).trans (hd i)).trans_lt hA
  intro x hx
  obtain ⟨x,hx',rfl⟩ := mem_map.mp hx
  exact (extend_node hi x Q).trans (Classical.byContradiction fun hg => h ⟨x,hx',hg⟩)

theorem update_image (hi : i ∉ S) (x : Fin a) :
    (insert i S).image (Function.update u i x) = insert x (S.image u) := by
  have he : S.image (Function.update u i x) = S.image u := by
    apply image_congr
    intro l hl
    rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
  rw [image_insert,he,Function.update_self]

theorem fill_step (hd : ∀ i, degreeOf (.inr i) Q ≤ R) (hi : i ∉ S)
    (hs : R + b / 2 < a)
    (hm : ∀ x, marks u S x ≤ 2) (hk : min S.card (a-R) ≤ (S.image u).card)
    (hn : rename (partialPlace u S) Q ≠ 0) :
    ∃ w : Fin b → Fin a, (∀ x, marks w (insert i S) x ≤ 2) ∧
      min (insert i S).card (a-R) ≤ ((insert i S).image w).card ∧
      rename (partialPlace w (insert i S)) Q ≠ 0 := by
  by_cases h : S.card < a-R
  · have hc : R < ((S.image u)ᶜ).card := by
      rw [card_compl,Fintype.card_fin]
      have := card_image_le (s:=S) (f:=u)
      omega
    obtain ⟨x,hx,he⟩ := next_node hd hi hn hc
    have hx' := mem_compl.mp hx
    have hl : marks u S x = 0 := by
      rw [marks,card_eq_zero,filter_eq_empty_iff]
      exact fun l hl e => hx' (mem_image.mpr ⟨l,hl,e⟩)
    refine ⟨_,marks_extend hi hm (i:=x) (by omega),?_,he⟩
    rw [update_image hi,card_insert_of_not_mem hx',card_insert_of_not_mem hi]
    omega
  · have hc : R < (univ.filter fun x => marks u S x < 2).card := by
      have hb : (insert i S).card ≤ b := by simpa using card_le_univ (insert i S)
      rw [card_insert_of_not_mem hi] at hb
      have := available (h:=b/2) u S (by omega)
      omega
    obtain ⟨x,hx,he⟩ := next_node hd hi hn hc
    refine ⟨_,marks_extend hi hm (mem_filter.mp hx).2,?_,he⟩
    rw [update_image hi]
    exact le_trans (by omega : min (insert i S).card (a-R) ≤ (S.image u).card)
      (card_le_card (subset_insert _ _))

theorem complete_nodes (hd : ∀ i, degreeOf (.inr i) Q ≤ R) (hs : R + b / 2 < a)
    (hn : Q ≠ 0) : ∃ u : Fin b → Fin a, Complete R u ∧ place u Q ≠ 0 := by
  have aux (S : Finset (Fin b)) : ∃ w : Fin b → Fin a, (∀ x, marks w S x ≤ 2) ∧
      min S.card (a-R) ≤ (S.image w).card ∧ rename (partialPlace w S) Q ≠ 0 := by
    induction S using Finset.induction_on with
    | empty =>
      let w := fun _ : Fin b => (⟨0,by omega⟩ : Fin a)
      have he : partialPlace w ∅ = id := by funext x; cases x <;> simp [partialPlace]
      exact ⟨w,by simp [marks],by simp,by simpa [he] using hn⟩
    | @insert i S hi ih =>
      obtain ⟨u,hm,hk,h⟩ := ih
      exact fill_step hd hi hs hm hk h
  obtain ⟨u,hm,hk,h⟩ := aux univ
  have he : partialPlace u univ = Sum.inl ∘ Sum.elim id u := by
    funext x; cases x <;> simp [partialPlace]
  rw [he,← rename_rename] at h
  refine ⟨u,⟨hm,by simpa using hk⟩,fun hz => h ?_⟩
  exact (congrArg (rename Sum.inl) hz).trans (map_zero _)

end FQHEResearch.PairedH03
