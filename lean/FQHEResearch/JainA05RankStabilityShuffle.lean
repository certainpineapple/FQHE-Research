import FQHEResearch.JainA05RankStabilityShell
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Paper I, §11. A permutation of occupied rows is equivalently
an internal row subset together with two within-block permutations. -/

open Equiv Equiv.Perm
namespace FQHEResearch.JainA05RankStability.Exterior

variable {m u v : ℕ}

abbrev BlockRows (m u : ℕ) := {S : Finset (Fin m) // S.card = u}
abbrev Layout (m u v : ℕ) := Fin m ≃ Fin v ⊕ Fin u

theorem layout_size (e : Layout m u v) : u+v = m := by
  have h := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  omega

def inside (T : BlockRows m u) : Fin u ↪o Fin m := T.val.orderEmbOfFin T.property

def outside (e : Layout m u v) (T : BlockRows m u) : Fin v ↪o Fin m :=
  T.valᶜ.orderEmbOfFin (by
    rw [Finset.card_compl,T.property,Fintype.card_fin]
    have := layout_size e
    omega)

theorem inside_mem (T : BlockRows m u) (i) : inside T i ∈ T.val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem outside_mem (e : Layout m u v) (T : BlockRows m u) (i) : outside e T i ∈ T.valᶜ :=
  Finset.orderEmbOfFin_mem _ _ _

theorem in_out_ne (e : Layout m u v) (T : BlockRows m u) (i j) :
    inside T i ≠ outside e T j := by
  intro h
  exact (Finset.mem_compl.mp (outside_mem e T j)) (h ▸ inside_mem T i)

noncomputable def orderBlocks (e : Layout m u v) (T : BlockRows m u) :
    Fin v ⊕ Fin u ≃ Fin m :=
  Equiv.ofBijective (Sum.elim (outside e T) (inside T)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,Fintype.card_congr e.symm⟩
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((outside e T).injective h)
    · exact False.elim (in_out_ne e T j i h.symm)
    · exact False.elim (in_out_ne e T i j h)
    · exact congrArg Sum.inr ((inside T).injective h))

abbrev Shuffle (m u v : ℕ) := BlockRows m u × Perm (Fin u) × Perm (Fin v)

noncomputable def joined (e : Layout m u v) (x : Shuffle m u v) : Perm (Fin m) :=
  (e.trans (Equiv.sumCongr x.2.2 x.2.1)).trans (orderBlocks e x.1)

theorem joined_in (e : Layout m u v) (x : Shuffle m u v) (i) :
    joined e x (e.symm (Sum.inr i)) = inside x.1 (x.2.1 i) := by
  rw [joined, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem joined_out (e : Layout m u v) (x : Shuffle m u v) (i) :
    joined e x (e.symm (Sum.inl i)) = outside e x.1 (x.2.2 i) := by
  rw [joined, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem joined_inj (e : Layout m u v) : Function.Injective (joined e) := by
  rintro ⟨S,α,β⟩ ⟨T,γ,δ⟩ h
  have hi (i) : inside S (α i) = inside T (γ i) := by
    have he := DFunLike.congr_fun h (e.symm (Sum.inr i))
    rw [joined_in, joined_in] at he
    exact he
  have hs : S = T := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [S.property,T.property])
    intro b hb
    have hm : b ∈ Set.range (inside S) := by
      rw [inside, Finset.range_orderEmbOfFin]
      exact hb
    obtain ⟨i,rfl⟩ := hm
    obtain ⟨j,rfl⟩ := α.surjective i
    rw [hi]
    exact inside_mem _ _
  subst T
  have ha : α = γ := Equiv.ext fun i => (inside S).injective (hi i)
  have hb : β = δ := by
    apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h (e.symm (Sum.inl i))
    rw [joined_out,joined_out] at he
    exact (outside e S).injective he
  rw [ha,hb]

theorem joined_card (e : Layout m u v) : Fintype.card (Shuffle m u v) = Fintype.card (Perm (Fin m)) := by
  have hb : Fintype.card (BlockRows m u) = m.choose u := by
    let E : BlockRows m u ≃ {S // S ∈ (Finset.univ : Finset (Fin m)).powersetCard u} :=
      Equiv.subtypeEquivRight (fun S => by simp)
    rw [Fintype.card_congr E]
    simp
  unfold Shuffle
  rw [Fintype.card_prod, Fintype.card_prod, hb]
  simp only [Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.mul_assoc, ← Nat.choose_mul_factorial_mul_factorial (show u ≤ m by
    have := layout_size e; omega), show m-u = v by have := layout_size e; omega]

noncomputable def shuffleEquiv (e : Layout m u v) : Shuffle m u v ≃ Perm (Fin m) :=
  Equiv.ofBijective (joined e)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨joined_inj e, joined_card e⟩)

end FQHEResearch.JainA05RankStability.Exterior
