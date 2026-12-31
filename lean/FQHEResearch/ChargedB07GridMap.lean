import FQHEResearch.ChargedB07GridRaw

/-! A coincidence surviving the graph product factors through
the designated pairing. At equal pair count the two quotient maps
differ only by a relabelling of the two classes. -/

open MvPolynomial
namespace FQHEResearch.TwoHoles.Grid

variable {k b a c : ℕ}

def sectionMap : W k b → V k b := Sum.elim left lone

@[simp] theorem merge_section (w : W k b) : merge (sectionMap w) = w := by
  cases w <;> rfl

theorem merge_single (u : V k b) (t : Fin b) (h : merge u = .inr t) : u = lone t := by
  rcases u with i|i|r <;> simp [merge] at h
  rw [h]; rfl

theorem factors (e : V k b ≃ V a c)
    (h : rename (merge ∘ e) (raw k b) ≠ 0) :
    ∃ f : W a c → W k b, Function.Surjective f ∧
      (∀ u, f (merge (e u)) = merge u) ∧
      ∀ i, ∃ j, f (.inl i) = .inl j := by
  let f (w : W a c) := merge (e.symm (sectionMap w))
  have hf (u) : f (merge (e u)) = merge u := by
    apply (raw_ne _).mp h
    simp
  refine ⟨f,?_,hf,?_⟩
  · exact fun w => ⟨merge (e (sectionMap w)),(hf _).trans (merge_section w)⟩
  intro i
  cases he : f (.inl i) with
  | inl j => exact ⟨j,rfl⟩
  | inr t =>
    have hr : merge (e.symm (right i)) = .inr t := by
      rw [← hf,e.apply_symm_apply]
      exact he
    have hl : merge (e.symm (left i)) = .inr t := he
    have hh := e.symm.injective ((merge_single _ _ hl).trans (merge_single _ _ hr).symm)
    cases hh

theorem too_many (e : V k b ≃ V a c) (h : k < a) :
    rename (merge ∘ e) (raw k b) = 0 := by
  by_contra hn
  obtain ⟨f,hf,_⟩ := factors e hn
  have hv := Fintype.card_congr e
  rw [card_v,card_v] at hv
  have hw := Fintype.card_le_of_surjective f hf
  simp only [W,Fintype.card_sum,Fintype.card_fin] at hw
  omega

theorem relabelling (e : Equiv.Perm (V k b))
    (h : rename (merge ∘ e) (raw k b) ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin b)),
      merge ∘ e = Sum.map σ τ ∘ merge := by
  obtain ⟨f,hf,he,hh⟩ := factors e h
  have hi := (Finite.injective_iff_surjective).mpr hf
  choose g hg using hh
  have hg' : Function.Injective g := by
    intro i j h
    exact Sum.inl.inj (hi (by rw [hg,hg,h]))
  let r := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg')
  have hs (i : Fin b) : ∃ j, f (.inr i) = .inr j := by
    cases ht : f (.inr i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j =>
      obtain ⟨l,hl⟩ := r.surjective j
      have h := hi (ht.trans (by rw [hg]; exact congrArg Sum.inl hl.symm))
      cases h
  choose u hu using hs
  have hu' : Function.Injective u := by
    intro i j h
    exact Sum.inr.inj (hi (by rw [hu,hu,h]))
  let v := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu')
  have hf' : f = Sum.map r v := by
    funext w
    cases w with
    | inl i => exact hg i
    | inr t => exact hu t
  refine ⟨r.symm,v.symm,?_⟩
  funext w
  simp only [Function.comp_apply]
  rw [← he w,hf']
  cases merge (e w) <;> simp

end FQHEResearch.TwoHoles.Grid
