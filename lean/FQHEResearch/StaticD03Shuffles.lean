import FQHEResearch.StaticD03Alternant

/-! A permutation preserving the two pole tags is uniquely a pair of
permutations. Factor its exchange character as well. -/

namespace FQHEResearch.StaticD03.Sphere
open Equiv
noncomputable section

variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def tag : S ⊕ T → Bool := Sum.elim (fun _ => true) (fun _ => false)

def preserve (σ : Perm (S ⊕ T)) := ∀ i, tag (σ i) = tag i

def bothPerm (z : Perm S × Perm T) : Perm (S ⊕ T) := Equiv.sumCongr z.1 z.2

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
theorem bothPerm_inj : Function.Injective (bothPerm (S := S) (T := T)) := by
  intro a b h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact Sum.inl.inj (DFunLike.congr_fun h (.inl i))
  · apply Equiv.ext
    intro j
    exact Sum.inr.inj (DFunLike.congr_fun h (.inr j))

omit [DecidableEq S] [DecidableEq T] in
theorem factor_perm (σ : Perm (S ⊕ T)) (h : preserve σ) : σ ∈ Set.range bothPerm := by
  have hl (i : S) : ∃ j : S, σ (.inl i) = .inl j := by
    have H := h (.inl i)
    cases he : σ (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => simp [he, tag] at H
  have hr (i : T) : ∃ j : T, σ (.inr i) = .inr j := by
    have H := h (.inr i)
    cases he : σ (.inr i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j => simp [he, tag] at H
  choose f hf using hl
  choose g hg using hr
  have hfi : Function.Injective f := by
    intro i j hij
    apply Sum.inl.inj (α := S) (β := T)
    apply σ.injective
    rw [hf,hf,hij]
  have hgi : Function.Injective g := by
    intro i j hij
    apply Sum.inr.inj (α := S) (β := T)
    apply σ.injective
    rw [hg,hg,hij]
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi),
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi)),?_⟩
  apply Equiv.ext
  rintro (i|i)
  · exact (hf i).symm
  · exact (hg i).symm

theorem character_both (p : ℕ) (σ : Perm S) (τ : Perm T) :
    character p (bothPerm (σ,τ)) = character p σ * character p τ := by
  simp [bothPerm, character, Equiv.Perm.sign_sumCongr, mul_pow]

theorem sum_preserving (p : ℕ) (K : Perm (S ⊕ T) → ℝ)
    (h : ∀ σ, K σ ≠ 0 → preserve σ) :
    (∑ σ, character p σ * K σ) =
      ∑ σ : Perm S, ∑ τ : Perm T, (character p σ * character p τ) * K (bothPerm (σ,τ)) := by
  symm
  rw [← Fintype.sum_prod_type' (f := fun σ τ =>
    (character p σ * character p τ) * K (bothPerm (σ,τ)))]
  apply Fintype.sum_of_injective bothPerm bothPerm_inj
  · intro i hi
    rw [show K i = 0 by by_contra hn; exact hi (factor_perm i (h i hn)), mul_zero]
  · rintro ⟨σ,τ⟩
    rw [character_both]

end
end FQHEResearch.StaticD03.Sphere