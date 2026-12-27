import FQHEResearch.JainA05LocalAction
import FQHEResearch.JainA05LocalKernel

/-! Paper I, §§9 and 12. Physical exchange and every relative
ideal pass to a spectator coefficient. Multiplication by a
spectator difference commutes through a disjoint operator. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05LocalRestriction
open JainA02RelativeIdeal JainA02PhysicalH0 JainA05RankStability.Exterior
open JainA05Detector JainA05LocalAction JainA05ProbeIdeal JainA05LocalKernel
open JainA08Occupation JainA08Orbit

variable {N u q p : ℕ}

def liftPerm (e : Split N u q) (σ : Perm (Fin (q+1))) : Perm (Fin (N+1)) :=
  e.symm.permCongr (Equiv.sumCongr (Equiv.refl _) σ)

theorem lift_character (e : Split N u q) (p : ℕ) (σ : Perm (Fin (q+1))) :
    character p (liftPerm e σ) = character p σ := by
  rw [character,character,liftPerm,Perm.sign_permCongr,Perm.sign_sumCongr,
    Perm.sign_refl,one_mul]

theorem lift_in (e : Split N u q) (σ : Perm (Fin (q+1))) (i : Fin (q+1)) :
    liftPerm e σ (inIdx e i) = inIdx e (σ i) := by
  change e.symm (Equiv.sumCongr (Equiv.refl _) σ (e (e.symm (.inr i)))) = _
  rw [e.apply_symm_apply]
  rfl

theorem coefficient_perm (e : Split N u q) (σ : Perm (Fin (q+1))) (d : Exp u) (F : P N) :
    coefficient e d (rename (liftPerm e σ) F) = rename σ (coefficient e d F) := by
  have ho : liftPerm e σ ∘ outIdx e = outIdx e := by
    funext i
    change e.symm (Equiv.sumCongr (Equiv.refl _) σ (e (e.symm (.inl i)))) = _
    rw [e.apply_symm_apply]
    rfl
  have hi : liftPerm e σ ∘ inIdx e = inIdx e ∘ σ := funext (lift_in e σ)
  induction F using pure_induction e with
  | hadd F G hF hG => simp only [map_add,hF,hG]
  | hmul f g =>
    rw [map_mul,rename_rename,rename_rename,ho,hi,← rename_rename,coefficient_pure,
      coefficient_pure,map_smul]

theorem coefficient_relative (e : Split N u q) (d : Exp u)
    {S : Finset (Fin (q+1))} {o : Fin (q+1)} {c : ℕ} {F : P N}
    (hF : F ∈ relativeIdeal (inIdx e o) (S.image (inIdx e)) c) :
    coefficient e d F ∈ relativeIdeal o S c := by
  classical
  have hs (i : {i // i ∈ S.image (inIdx e)}) : ∃ j : {j // j ∈ S}, inIdx e j = i.val := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp i.prop
    exact ⟨⟨j,hj⟩,he⟩
  choose r hr using hs
  apply transport (coefficient e d) r _ hF
  intro i G
  have he : diff (inIdx e o) i.val = rename (inIdx e) (diff o (r i).val) := by
    simp [diff,hr]
  rw [he,coefficient_mul]

theorem coefficient_K (e : Split N u q) (d : Exp u) {F : P N}
    (hF : F ∈ K N p) : coefficient e d F ∈ K q p := by
  refine ⟨(statistics_iff _ _).mpr ?_,?_⟩
  · intro σ
    rw [← coefficient_perm,(statistics_iff _ _).mp hF.1,map_smul,lift_character]
  · intro S hS o ho
    have hc : (S.image (inIdx e)).card = S.card :=
      Finset.card_image_of_injective _ (inIdx_inj e)
    have hm : S.image (inIdx e) ∈ activeClusters N := by
      simpa [activeClusters,hc] using hS
    have h := hF.2 _ hm (inIdx e o) (Finset.mem_image_of_mem _ ho)
    rw [hc] at h
    exact coefficient_relative e d h

theorem extend_relative (e : Split N u q) (h : Action q)
    {S : Finset (Fin (N+1))} {o : Fin (N+1)} {c : ℕ} {F : P N}
    (hs : ∀ i ∈ S, i ∉ insideSet e) (ho : o ∈ S) (hF : F ∈ relativeIdeal o S c) :
    extend e h F ∈ relativeIdeal o S c := by
  apply transport (extend e h) id _ hF
  intro i G
  rw [diff,sub_mul,map_sub,extend_outside e h (hs _ i.prop),
    extend_outside e h (hs _ ho),diff,sub_mul]
  rfl

end FQHEResearch.JainA05LocalRestriction
