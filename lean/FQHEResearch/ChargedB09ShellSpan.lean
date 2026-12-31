import FQHEResearch.ChargedB09AllLayers
import FQHEResearch.ChargedB08Filtration

/-! Exact pure-shell generator span for the physical promoted cuts.
Use existing checked one-particle expansions and multilinearity, not
another set of numerical checks. -/
namespace FQHEResearch.ChargedB09
open Promotion

private theorem slater_span_rows {p q m : ℕ}
    (S : Fin (q+1) → Set (Row (p*q) m)) (L : Submodule ℂ (State q))
    (hs : ∀ W, (∀ i, W i ∈ S i) → slater p W ∈ L)
    (W : Fin (q+1) → Row (p*q) m) (hw : ∀ i, W i ∈ Submodule.span ℂ (S i)) :
    slater p W ∈ L :=
  span_rows (detRows p q m) S L hs W hw

noncomputable def shellCut (a d : ℕ) : Submodule ℂ (State 7) :=
  Submodule.span ℂ {f | ∃ (L I : Fin 8 → ℕ) (S : Finset (Fin 8)),
    S.card ≤ a ∧ (∀ i, L i ≤ if i ∈ S then d else 1) ∧
    (∀ i, I i < 4+2*L i) ∧
    f = slater (q:=7) (m:=3) 2 (fun i => (orbital (L i) (I i)).op)}

/-- The checked pure-shell to spinor-row expansion gives the physical
inclusion at every depth used for lower bounds (through depth 3). -/
theorem shellCut_le_cut (a d : ℕ) (hd : d ≤ 3) :
    shellCut a d ≤ cut 2 7 3 a d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L,I,S,hS,hL,hI,rfl⟩
  let bound := fun i : Fin 8 => if i ∈ S then d else 1
  refine slater_span_rows (p:=2) (q:=7) (m:=3)
    (fun i => {R | ∃ w : Mode 3, w.depth ≤ bound i ∧ R = w.row 14})
    _ ?_ (fun i => (orbital (L i) (I i)).op) ?_
  · intro W hW
    choose w hw he using (show ∀ i, ∃ w : Mode 3, w.depth ≤ bound i ∧ W i = w.row 14 from hW)
    apply Submodule.subset_span
    refine ⟨w,S,hS,hw,?_⟩
    change slater 2 W = projected 2 w
    rw [projected_eq,funext he]
  · intro i
    change (orbital (L i) (I i)).op ∈ band 14 3 (bound i)
    have hb : bound i ≤ 3 := by dsimp [bound]; split <;> omega
    exact pure_mem ((hL i).trans hb) (hL i) (hI i)

set_option maxRecDepth 2048 in
/-- The checked reverse row expansion gives the opposite inclusion
when the physical depth is at most two. -/
theorem cut_le_shellCut (a d : ℕ) (hd : d ≤ 2) :
    cut 2 7 3 a d ≤ shellCut a d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,S,hS,hw,rfl⟩
  rw [projected_eq]
  let bound := fun i : Fin 8 => if i ∈ S then d else 1
  refine slater_span_rows (p:=2) (q:=7) (m:=3)
    (fun i => {R | ∃ l j : ℕ, l ≤ bound i ∧ j < 4+2*l ∧ R = (orbital l j).op})
    _ ?_ (fun i => (w i).row 14) ?_
  · intro W hW
    choose L I hL hI he using (show ∀ i, ∃ l j : ℕ,
      l ≤ bound i ∧ j < 4+2*l ∧ W i = (orbital l j).op from hW)
    apply Submodule.subset_span
    exact ⟨L,I,S,hS,hL,hI,congrArg (slater (q:=7) (m:=3) 2) (funext he)⟩
  · intro i
    change (w i).row 14 ∈ layers (bound i)
    have hb : bound i ≤ 2 := by dsimp [bound]; split <;> omega
    rw [← low_layers hb]
    exact mode_mem _ (hw i)

theorem shellCut_eq_cut (a d : ℕ) (hd : d ≤ 2) :
    shellCut a d = cut 2 7 3 a d :=
  le_antisymm (shellCut_le_cut a d (by omega)) (cut_le_shellCut a d hd)

/-- An unrestricted special row can be expanded in the existing
depth-14 shell span, while the ordinary rows stay in depth one.
This does not claim that the high shell irreps already carry the
correct highest-weight lifts. -/
theorem unrestricted_le_shellCut14 (a : ℕ) :
    F 2 7 3 a ≤ shellCut a 14 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨W,S,hS,hW,rfl⟩
  let bound := fun i : Fin 8 => if i ∈ S then 14 else 1
  refine slater_span_rows (p:=2) (q:=7) (m:=3)
    (fun i => {R | ∃ l j : ℕ, l ≤ bound i ∧ j < 4+2*l ∧ R = (orbital l j).op})
    _ ?_ W ?_
  · intro U hU
    choose L I hL hI he using (show ∀ i, ∃ l j : ℕ,
      l ≤ bound i ∧ j < 4+2*l ∧ U i = (orbital l j).op from hU)
    apply Submodule.subset_span
    exact ⟨L,I,S,hS,hL,hI,congrArg (slater (q:=7) (m:=3) 2) (funext he)⟩
  · intro i
    change W i ∈ layers (bound i)
    by_cases hi : i ∈ S
    · simp [bound,hi,layers_full]
    · simp only [bound,if_neg hi]
      rw [← low_layers (by decide : (1:ℕ) ≤ 2)]
      exact hW i hi

theorem shellCut14_le_unrestricted (a : ℕ) :
    shellCut a 14 ≤ F 2 7 3 a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L,I,S,hS,hL,hI,rfl⟩
  apply slater_mem _ S hS
  intro i hi
  have hl : L i ≤ 1 := by simpa only [if_neg hi] using hL i
  exact pure_mem (by omega) hl (hI i)

theorem shellCut14_eq_unrestricted (a : ℕ) :
    shellCut a 14 = F 2 7 3 a :=
  le_antisymm (shellCut14_le_unrestricted a) (unrestricted_le_shellCut14 a)

end FQHEResearch.ChargedB09
