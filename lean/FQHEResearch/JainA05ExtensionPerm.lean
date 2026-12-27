import FQHEResearch.JainA05ExtensionSlice

/-! The stabilizer of the spectator is the internal permutation group.
Both character factors cancel on each term of this stabilizer. -/

open MvPolynomial
namespace FQHEResearch.JainA05Extension
open JainA02RelativeIdeal JainA05RankStability.Exterior
open JainA05Alternant JainA05LocalKernel JainA08Orbit

variable {N r p : ℕ}

theorem internal_last (e : NewSite N r) (τ : Equiv.Perm (Fin (r+1))) :
    internalPerm e τ (last e) = last e := by
  simp [internalPerm,last,outIdx,Equiv.permCongr_apply]

theorem internal_inner (e : NewSite N r) (τ : Equiv.Perm (Fin (r+1))) (i) :
    internalPerm e τ (inIdx e i) = inIdx e (τ i) := by
  simp [internalPerm,inIdx,Equiv.permCongr_apply]

theorem internal_injective (e : NewSite N r) : Function.Injective (internalPerm e) := by
  intro a b he
  apply Equiv.ext
  intro i
  apply inIdx_inj e
  rw [← internal_inner, he,internal_inner]

theorem internal_of_fixed (e : NewSite N r) (σ : Equiv.Perm (Fin (N+1)))
    (hs : σ (last e) = last e) : ∃ τ, internalPerm e τ = σ := by
  have h (i : Fin (r+1)) : ∃ j, inIdx e j = σ (inIdx e i) := by
    apply other
    exact fun he => last_ne e i (σ.injective (hs.trans he.symm))
  choose g hg using h
  have hi : Function.Injective g := fun i j hij => inIdx_inj e (σ.injective
    ((hg i).symm.trans ((congrArg (inIdx e) hij).trans (hg j))))
  let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  refine ⟨τ, Equiv.ext fun v => ?_⟩
  by_cases he : v = last e
  · rw [he,internal_last,hs]
  obtain ⟨i,rfl⟩ := other e v he
  rw [internal_inner]
  exact hg i

theorem exchange_slice (e : NewSite N r) {f : P r} (hf : f ∈ K r p) :
    coefficient e (point (topIndex r p (height e p f)))
      (exchange N p (seed e p (height e p f) f)) = ((r+1).factorial : ℂ) • f := by
  rw [exchange_apply,map_sum]
  symm
  calc
    _ = ∑ _τ : Equiv.Perm (Fin (r+1)), f := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    _ = _ := by
      apply Finset.sum_bij_ne_zero (fun τ _ _ => internalPerm e τ)
      · exact fun _ _ _ => Finset.mem_univ _
      · exact fun _ _ _ _ _ _ h => internal_injective e h
      · intro σ _ hne
        have hs : σ (last e) = last e := by
          by_contra hm
          rw [map_smul,moved_slice e p f σ hm,smul_zero] at hne
          contradiction
        obtain ⟨τ,rfl⟩ := internal_of_fixed e σ hs
        have hn : f ≠ 0 := by
          intro he
          rw [map_smul,coefficient_perm,seed_slice,he,map_zero,smul_zero] at hne
          contradiction
        exact ⟨τ,Finset.mem_univ _,hn,rfl⟩
      · intro τ _ _
        have he : character p (internalPerm e τ) = character p τ := by
          rw [character,character,internalPerm_sign]
        rw [map_smul,coefficient_perm,seed_slice,(statistics_iff p f).mp hf.1,he,
          smul_smul,character_square,one_smul]

end FQHEResearch.JainA05Extension
