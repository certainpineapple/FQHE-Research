import FQHEResearch.ChargedB06ShellRows
import FQHEResearch.ChargedB02QHOriginalPlusD

/-! Index the three occupations by the two omitted orbitals. -/

namespace FQHEResearch.ChargedB06.Shell

abbrev Upper := chargedB02HighIndex 2 6
abbrev Mixed := Fin 4 × Fin 6
abbrev Lower := chargedB02HighIndex 2 4
abbrev Holes := Upper ⊕ Mixed ⊕ Lower

theorem capacities :
    Fintype.card Upper = 15 ∧ Fintype.card Mixed = 24 ∧ Fintype.card Lower = 6 ∧
    Fintype.card Holes = 45 := by
  simp only [Holes, Upper, Mixed, Lower, Fintype.card_sum, chargedB02HighIndex_card,
    Fintype.card_prod, Fintype.card_fin]
  decide

def missing : Holes → Finset Orbital
  | .inl s => s.val.map Function.Embedding.inr
  | .inr (.inl t) => {Sum.inl t.1, Sum.inr t.2}
  | .inr (.inr s) => s.val.map Function.Embedding.inl

theorem missing_card (s : Holes) : (missing s).card = 2 := by
  rcases s with s|t|s
  · rw [missing, Finset.card_map]
    exact (Finset.mem_powersetCard.mp s.property).2
  · simp [missing]
  · rw [missing, Finset.card_map]
    exact (Finset.mem_powersetCard.mp s.property).2

private theorem in_left (s : Upper) (i : Fin 4) : Sum.inl i ∉ missing (.inl s) := by
  simp [missing]

private theorem in_right (s : Lower) (i : Fin 6) :
    Sum.inr i ∉ missing (.inr (.inr s)) := by
  simp [missing]

private theorem disjoint_holes (s : Upper) (u : Lower) :
    missing (.inl s) ≠ missing (.inr (.inr u)) := by
  intro h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (missing (.inl s)).card by
    rw [missing_card]; decide)
  cases x with
  | inl i => exact in_left s i hx
  | inr i => exact in_right u i (h ▸ hx)

theorem missing_injective : Function.Injective missing := by
  rintro (s|t|u) (s'|t'|u') h
  · exact congrArg Sum.inl (Subtype.ext (Finset.map_injective _ h))
  · exact (in_left s t'.1 (h.symm ▸ by simp [missing])).elim
  · exact (disjoint_holes s u' h).elim
  · exact (in_left s' t.1 (h ▸ by simp [missing])).elim
  · have ha : Sum.inl t.1 ∈ missing (.inr (.inl t')) := h ▸ by simp [missing]
    have hb : Sum.inr t.2 ∈ missing (.inr (.inl t')) := h ▸ by simp [missing]
    simp only [missing, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at ha hb
    rw [Prod.ext ha hb]
  · exact (in_right u' t.2 (h ▸ by simp [missing])).elim
  · exact (disjoint_holes s' u h.symm).elim
  · exact (in_right u t'.2 (h.symm ▸ by simp [missing])).elim
  · exact congrArg (fun z : Lower => (Sum.inr (Sum.inr z) : Holes))
      (Subtype.ext (Finset.map_injective _ h))

def occupied (s : Holes) := (missing s)ᶜ

theorem occupied_card (s : Holes) : (occupied s).card = 8 := by
  rw [occupied, Finset.card_compl, missing_card]
  simp [Orbital]

noncomputable def order (s : Holes) : Fin 8 ≃ ↥(occupied s) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, occupied_card])

noncomputable def tuple (s : Holes) (i : Fin 8) := (order s i).val

theorem tuple_injective (s : Holes) : Function.Injective (tuple s) :=
  fun _ _ h => (order s).injective (Subtype.ext h)

end FQHEResearch.ChargedB06.Shell
