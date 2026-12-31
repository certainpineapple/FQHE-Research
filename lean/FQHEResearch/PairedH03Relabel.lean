import FQHEResearch.PairedH03Paint

/-! Reindex all vertices by a color-preserving permutation. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

def conjugate (σ : Equiv.Perm I) (p : I → I) := σ ∘ p ∘ σ.symm

omit [DecidableEq I] in
theorem arrow_conjugate (σ : Equiv.Perm I) (hσ : ∀ i, σ i ∈ B ↔ i ∈ B)
    (h : admissible B univ p) : admissible B univ (conjugate σ p) := by
  constructor
  · intro i hi
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨_,h₁,h₂⟩ := h.1 _ ((hσ i).mp hi)
    simp [conjugate,h₁,h₂]
  intro i hi
  obtain ⟨i,rfl⟩ := σ.surjective i
  simp [conjugate,h.2 _ (mt (hσ i).mpr hi)]

omit [Fintype I] [DecidableEq I] in
theorem prod_perm (σ : Equiv.Perm I) (S : Finset I) (hσ : ∀ i, σ i ∈ S ↔ i ∈ S)
    (f g : I → R) (h : ∀ i, f i = g (σ i)) :
    ∏ i ∈ S, f i = ∏ i ∈ S, g i := by
  apply prod_bij' (fun i _ => σ i) (fun i _ => σ.symm i)
  · exact fun _ hi => (hσ _).mpr hi
  · intro i hi
    rw [← hσ,σ.apply_symm_apply]
    exact hi
  · exact fun _ _ => σ.symm_apply_apply _
  · exact fun _ _ => σ.apply_symm_apply _
  exact fun _ _ => h _

omit [Fintype I] [DecidableEq I] in
theorem row_perm (σ : Equiv.Perm I) (x : I → R) (S T : Finset I)
    (hσ : ∀ i, σ i ∈ T ↔ i ∈ S) (i : I) :
    rowProd (x ∘ σ) S i = rowProd x T (σ i) := by
  apply prod_bij' (fun i _ => σ i) (fun i _ => σ.symm i)
  · exact fun _ hi => (hσ _).mpr hi
  · intro i hi
    rw [← hσ,σ.apply_symm_apply]
    exact hi
  · exact fun _ _ => σ.symm_apply_apply _
  · exact fun _ _ => σ.apply_symm_apply _
  exact fun _ _ => rfl

theorem paint_perm (σ : Equiv.Perm I) (hσ : ∀ i, σ i ∈ B ↔ i ∈ B) (z : R) (x : I → R) :
    paint z (x ∘ σ) univ B = paint z x univ B := by
  rw [paint,paint]
  congr 1
  · apply prod_perm σ _ (by simp [hσ])
    intro i
    apply row_perm
    intro j
    simp [hσ]
  apply sum_bij' (fun p _ => conjugate σ p) (fun p _ => conjugate σ.symm p)
  · exact fun _ hp => arrows_iff.mpr (arrow_conjugate σ hσ (arrows_iff.mp hp))
  · exact fun _ hp => arrows_iff.mpr (arrow_conjugate σ.symm
      (fun i => by rw [← hσ (σ.symm i),σ.apply_symm_apply]) (arrows_iff.mp hp))
  · intro p _; funext i; simp [conjugate]
  · intro p _; funext i; simp [conjugate]
  intro p _
  apply prod_perm σ _ hσ
  intro i
  simp only [blueRow,conjugate,Function.comp_apply,σ.symm_apply_apply,hσ]
  congr 1
  apply row_perm
  intro l
  simp

end FQHEResearch.PairedH03.Graph
