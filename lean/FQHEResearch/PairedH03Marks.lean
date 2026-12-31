import FQHEResearch.PairedH03Exchange

/-! A marked specialization can have arbitrary free labels. Only the
fiber cardinalities affect it, by separate symmetry. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02RestrictionOrbit

variable {I : Type} [DecidableEq I] {k s : ℕ} {T : RPoly k s}
  {u w : Fin k → I} {a b : Fin s → I} {i j : I}

def multiplicityAt {d : ℕ} (a : Fin d → I) (i : I) :=
  (Finset.univ.filter fun t => a t = i).card

def markValue (u : Fin k → I) (a : Fin s → I) (T : RPoly k s) : MvPolynomial I ℂ :=
  rename (Sum.elim u a) T

omit [DecidableEq I] in
theorem mark_map {J : Type} (f : I → J) :
    rename f (markValue u a T) = markValue (f ∘ u) (f ∘ a) T := by
  rw [markValue,markValue,rename_rename]
  congr 2
  funext x
  cases x <;> rfl

theorem Reduced.equal (L : Reduced T)
    (hu : ∀ i, multiplicityAt u i = multiplicityAt w i)
    (ha : ∀ i, multiplicityAt a i = multiplicityAt b i) :
    markValue u a T = markValue w b T := by
  have hc (i) : Fintype.card {t // u t = i} = Fintype.card {t // w t = i} := by
    simp only [Fintype.card_subtype]; exact hu i
  have hd (i) : Fintype.card {t // a t = i} = Fintype.card {t // b t = i} := by
    simp only [Fintype.card_subtype]; exact ha i
  have he : Sum.elim u a = Sum.elim w b ∘ Sum.map (fiberPermutation u w hc) id ∘
      Sum.map id (fiberPermutation a b hd) := by
    funext x
    cases x with
    | inl t => exact congrFun (fiberPermutation_commutes _ _ hc).symm t
    | inr t => exact congrFun (fiberPermutation_commutes _ _ hd).symm t
  rw [markValue,he,← rename_rename,← rename_rename,L.symZ,L.sym,markValue]

theorem mult_perm (σ : Equiv.Perm I) (a : Fin s → I) (i : I) :
    multiplicityAt (σ ∘ a) i = multiplicityAt a (σ.symm i) := by
  simp [multiplicityAt,σ.apply_eq_iff_eq_symm_apply]

theorem marked (h : 0 < multiplicityAt a i) : ∃ t, a t = i := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp h
  exact ⟨t,(Finset.mem_filter.mp ht).2⟩

theorem other_mark {t : Fin s} (h : 2 ≤ multiplicityAt a i) : ∃ u, a u = i ∧ u ≠ t := by
  obtain ⟨u,hu,hn⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ.filter
    (fun v => a v = i)).card from h) t
  exact ⟨u,(Finset.mem_filter.mp hu).2,hn⟩

theorem mult_move (a : Fin s → I) (t : Fin s) (j r : I) :
    multiplicityAt (Function.update a t j) r + (if a t = r then 1 else 0) =
      multiplicityAt a r + (if j = r then 1 else 0) := by
  let A := Finset.univ.erase t
  have he : A.filter (fun u => Function.update a t j u = r) = A.filter (fun u => a u = r) := by
    apply Finset.filter_congr
    intro u hu
    rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  have ha : t ∉ A := Finset.not_mem_erase _ _
  have ht : (Finset.univ : Finset (Fin s)) = insert t A := (Finset.insert_erase
    (Finset.mem_univ _)).symm
  unfold multiplicityAt
  rw [ht,Finset.filter_insert,Finset.filter_insert,he,Function.update_self]
  split_ifs <;> simp only [Finset.card_insert_of_not_mem (show t ∉ A.filter
    (fun u => a u = r) by simp [ha])]

theorem mult_transfer {t : Fin s} (ht : a t = i) (hij : i ≠ j) :
    multiplicityAt (Function.update a t j) i + 1 = multiplicityAt a i ∧
    multiplicityAt (Function.update a t j) j = multiplicityAt a j + 1 := by
  constructor
  · simpa [ht,hij.symm] using mult_move a t j i
  · simpa [ht,hij] using mult_move a t j j

end FQHEResearch.PairedH03
