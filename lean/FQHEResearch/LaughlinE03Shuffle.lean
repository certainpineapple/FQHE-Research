import FQHEResearch.LaughlinE03Weights

/-! The interleaving of the rows of a rectangular diagram and its transpose. -/

namespace FQHEResearch.LaughlinE03
open Sum

variable {s a : ℕ}

noncomputable def heights (s : ℕ) (u : Fin a → ℕ) (r : Fin s) := Fintype.card {i // u i ≤ r.val}

theorem heights_bound (u : Fin a → ℕ) (r : Fin s) : heights s u r ≤ a := by
  simpa using Fintype.card_subtype_le (fun i => u i ≤ r.val)

theorem heights_mono (s : ℕ) (u : Fin a → ℕ) : Monotone (heights s u) := by
  intro i j hij
  exact Fintype.card_le_of_injective (fun t => ⟨t.val, le_trans t.property hij⟩)
    (by intro x y h; exact Subtype.ext (congrArg (fun t : {l // u l ≤ j.val} => t.val) h))

noncomputable def interleave (u : Fin a → ℕ) (hb : ∀ i, u i ≤ s) : Fin s ⊕ Fin a → Fin (s+a)
  | inl r => ⟨r.val + heights s u r, by have := heights_bound u r; omega⟩
  | inr i => ⟨i.val + u i, by have := hb i; omega⟩

private theorem add_idx {n : ℕ} {v : Fin n → ℕ} (h : Monotone v) (i j : Fin n)
    (he : i.val + v i = j.val + v j) : i = j := by
  rcases lt_trichotomy i j with hlt|heq|hgt
  · have := h hlt.le; omega
  · exact heq
  · have := h hgt.le; omega

variable (u : Fin a → ℕ) (hu : Monotone u) (hb : ∀ i, u i ≤ s)

include hu in
private theorem apart (r : Fin s) (i : Fin a) : r.val + heights s u r ≠ i.val + u i := by
  have h : i.val < heights s u r ↔ u i ≤ r.val :=
    Tuple.lt_card_le_iff_apply_le_of_monotone u r.val hu i
  omega

include hu in
theorem interleave_inj : Function.Injective (interleave u hb) := by
  rintro (r|i) (t|j) he
  · exact congrArg inl (add_idx (heights_mono s u) r t (congrArg Fin.val he))
  · exact False.elim (apart u hu r j (congrArg Fin.val he))
  · exact False.elim (apart u hu t i (congrArg Fin.val he.symm))
  · exact congrArg inr (add_idx hu i j (congrArg Fin.val he))

noncomputable def shuffle (hu : Monotone u) : Fin s ⊕ Fin a ≃ Fin (s+a) :=
  Equiv.ofBijective (interleave u hb)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨interleave_inj u hu hb, by simp⟩)

def topShift (e : Fin s ⊕ Fin a ≃ Fin (s+a)) (r : Fin s) := (e (inl r)).val - r.val
def botShift (e : Fin s ⊕ Fin a ≃ Fin (s+a)) (i : Fin a) := (e (inr i)).val - i.val

theorem top_shuffle (hu : Monotone u) : topShift (shuffle u hb hu) = heights s u := by
  funext r
  exact Nat.add_sub_cancel_left _ _

theorem bot_shuffle (hu : Monotone u) : botShift (shuffle u hb hu) = u := by
  funext i
  exact Nat.add_sub_cancel_left _ _

end FQHEResearch.LaughlinE03