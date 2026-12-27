import FQHEResearch.JainA08GraphRootRoute

/-! A tight labelling induces a permutation of the ordinary components
and a permutation of the two stars. -/

namespace FQHEResearch.JainA08Graph

variable {r : ℕ} {π : Equiv.Perm (Vertex 1 r)}

private theorem pair_route (f : Slot 1 r → Slot 1 r) (hf : Function.Injective f)
    (ha : ∀ j, f big ≠ regular j) (hb : ∀ j, f (small 0) ≠ regular j) :
    ∃ b : Bool, (f big = if b then small 0 else big) ∧
      (f (small 0) = if b then big else small 0) := by
  have hn := hf.ne (show (big : Slot 1 r) ≠ small 0 by simp [big,small])
  have star (s : Slot 1 r) (he : ∀ j, f s ≠ regular j) : f s = big ∨ f s = small 0 := by
    rcases hv : f s with ⟨⟩ | i | j
    · exact .inl rfl
    · rw [Subsingleton.elim i 0]; exact .inr rfl
    · exact False.elim (he j hv)
  rcases star big ha with h|h <;> rcases star (small 0) hb with k|k
  · exact False.elim (hn (h.trans k.symm))
  · exact ⟨false,h,k⟩
  · exact ⟨true,h,k⟩
  · exact False.elim (hn (h.trans k.symm))

private theorem ordinary_route (f : Slot 1 r → Slot 1 r) (hf : Function.Injective f)
    (b : Bool) (ha : f big = if b then small 0 else big)
    (hb : f (small 0) = if b then big else small 0) :
    ∃ p : Equiv.Perm (Fin r), ∀ s, f s = route b p s := by
  have hm (j : Fin r) : ∃ k, f (regular j) = regular k := by
    have hn := hf.ne (show (regular j : Slot 1 r) ≠ big by simp [big,regular])
    have hs := hf.ne (show (regular j : Slot 1 r) ≠ small 0 by simp [small,regular])
    rw [ha] at hn
    rw [hb] at hs
    rcases hv : f (regular j) with ⟨⟩ | i | k
    · cases b <;> simp [hv,big] at hn hs
    · rw [Subsingleton.elim i 0] at hv
      cases b <;> simp [hv,small] at hn hs
    · exact ⟨k,rfl⟩
  choose p hp using hm
  have hi : Function.Injective p := by
    intro j k hjk
    have H := hf ((hp j).trans ((congrArg regular hjk).trans (hp k).symm))
    simpa [regular] using H
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), ?_⟩
  rintro (⟨⟩|i|j)
  · exact ha
  · rw [Subsingleton.elim i 0]; exact hb
  · exact hp j

theorem Tight.routing (ht : Tight π) :
    ∃ (b : Bool) (p : Equiv.Perm (Fin r)), ∀ v, slot (π v) = route b p (slot v) := by
  let f (s : Slot 1 r) := slot (π (coreA s))
  obtain ⟨b,ha,hb⟩ := pair_route f ht.paired.inj
    (fun j => ht.special_not_regular big j (by decide) le_rfl)
    (fun j => ht.special_not_regular (small 0) j (by decide) (by simp [place,small]))
  obtain ⟨p,hp⟩ := ordinary_route f ht.paired.inj b ha hb
  refine ⟨b,p,?_⟩
  rintro ((s|i)|(s|i))
  · exact hp s
  · exact (ht.hitA i).trans (hp _)
  · exact (ht.paired.slots s).symm.trans (hp _)
  · exact (ht.hitB i (by omega)).trans (hp _)

theorem route_injective {a b : Bool} {p q : Equiv.Perm (Fin r)}
    (he : ∀ s, route a p s = route b q s) : a = b ∧ p = q := by
  constructor
  · have h := he big
    cases a <;> cases b <;> simp [big,small,route] at h ⊢
  · apply Equiv.ext
    intro j
    simpa [regular,route] using he (regular j)

end FQHEResearch.JainA08Graph
