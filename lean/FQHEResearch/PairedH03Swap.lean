import FQHEResearch.PairedH03Marks

/-! Polynomial equalities under center transpositions, before or after
moving one singleton to the other center. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

omit [Fintype I] in
theorem mult_inj (hu : Function.Injective u) (i : Fin k) :
    multiplicityAt u (u i) = 1 := by
  exact Finset.card_eq_one.mpr ⟨i,by ext; simp [hu.eq_iff]⟩

omit [Fintype I] in
theorem mult_swap {x y : I} {b : Fin s → I}
    (hx : multiplicityAt a x = multiplicityAt b y)
    (hy : multiplicityAt a y = multiplicityAt b x)
    (he : ∀ l, l ≠ x → l ≠ y → multiplicityAt a l = multiplicityAt b l) (l : I) :
    multiplicityAt (Equiv.swap x y ∘ a) l = multiplicityAt b l := by
  rw [mult_perm,Equiv.symm_swap]
  by_cases h : l = x
  · rwa [h,Equiv.swap_apply_left]
  by_cases g : l = y
  · rwa [g,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h g,he l h g]

omit [Fintype I] in
theorem Reduced.swap (L : Reduced T) (hu : Function.Injective u)
    (he : multiplicityAt a (u i) = multiplicityAt a (u j)) :
    rename (Equiv.swap (u i) (u j)) (markValue u a T) = markValue u a T := by
  rw [mark_map]
  exact L.equal (mult_swap ((mult_inj hu i).trans (mult_inj hu j).symm)
    ((mult_inj hu j).trans (mult_inj hu i).symm) (by intros; rfl))
    (mult_swap he he.symm (by intros; rfl))

omit [Fintype I] in
theorem Reduced.swap_move (L : Reduced T) (hu : Function.Injective u) (hij : i ≠ j)
    {r : Fin s} (hr : a r = u i) (he : multiplicityAt a (u i) = multiplicityAt a (u j)+1) :
    rename (Equiv.swap (u i) (u j)) (markValue u a T) =
      markValue u (Function.update a r (u j)) T := by
  rw [mark_map]
  apply L.equal (mult_swap ((mult_inj hu i).trans (mult_inj hu j).symm)
    ((mult_inj hu j).trans (mult_inj hu i).symm) (by intros; rfl))
  obtain ⟨hi,hj⟩ := mult_transfer hr (hu.ne hij)
  apply mult_swap (he.trans hj.symm) (by omega)
  intro l h g
  simpa [hr,h.symm,g.symm,eq_comm] using mult_move a r (u j) l

omit [Fintype I] in
theorem Reduced.pin (L : Reduced T) (hij : i ≠ j)
    (hi : 0 < multiplicityAt a (u i)) :
    rename (collapseAny (u j) (u i)) (markValue u a T) = 0 := by
  obtain ⟨r,hr⟩ := marked hi
  let f := collapseAny (u j) (u i) ∘ Sum.elim u a
  have he : f ∘ collapseCenterPair j i r = f := by
    funext x
    cases x with
    | inr _ => rfl
    | inl l =>
      by_cases h : l = j ∨ l = i
      · rcases h with rfl|rfl <;> simp [collapseCenterPair,f,collapseAny,hr]
      simp [collapseCenterPair,h]
  rw [markValue,rename_rename]
  change rename f T = 0
  rw [← he,← rename_rename,L.five _ _ hij.symm,map_zero]

theorem Reduced.equal_square (L : Reduced T) (hu : Function.Injective u) (hij : i ≠ j)
    (hi : 0 < multiplicityAt a (u i)) (he : multiplicityAt a (u i) = multiplicityAt a (u j)) :
    (X (u i) - X (u j))^2 ∣ markValue u a T :=
  generic_singleton_square _ _ (hu.ne hij.symm) _ (L.pin hij hi) (L.swap hu he.symm)

end FQHEResearch.PairedH03
