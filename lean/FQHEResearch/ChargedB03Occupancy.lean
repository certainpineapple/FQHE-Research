import FQHEResearch.ChargedB03Denominator

/-! Singleton labels can be forgotten after placement. This also
controls transpositions of two equally occupied centers. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02RestrictionOrbit

variable {k s h : ℕ} {T : RPoly k s} {a b : Fin s → Fin k} {i j : Fin k}

theorem Layer.place_occ (L : Layer h T) (he : ∀ i, occ a i = occ b i) :
    place a T = place b T := by
  have hc (i) : Fintype.card {t // a t = i} = Fintype.card {t // b t = i} := by
    simp only [Fintype.card_subtype]
    exact he i
  rw [← fiberPermutation_commutes _ _ hc,L.place_reorder]

theorem occ_perm (σ : Equiv.Perm (Fin k)) (a : Fin s → Fin k) (i : Fin k) :
    occ (σ ∘ a) i = occ a (σ.symm i) := by
  simp [occ,marks,σ.apply_eq_iff_eq_symm_apply]

theorem Layer.swap_place (L : Layer h T) (he : occ a i = occ a j) :
    rename (Equiv.swap i j) (place a T) = place a T := by
  rw [L.place_perm]
  apply L.place_occ
  intro r
  rw [occ_perm,Equiv.symm_swap]
  by_cases hi : r = i
  · simp [hi,he]
  by_cases hj : r = j
  · simp [hj,he]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem marked (h : 0 < occ a i) : ∃ t, a t = i := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp h
  exact ⟨t,(Finset.mem_filter.mp ht).2⟩

theorem other_mark {t : Fin s} (h : 2 ≤ occ a i) : ∃ u, a u = i ∧ u ≠ t := by
  obtain ⟨u,hu,hn⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ.filter
    (fun v => a v = i)).card from h) t
  exact ⟨u,(Finset.mem_filter.mp hu).2,hn⟩

theorem occ_move (a : Fin s → Fin k) (t : Fin s) (j r : Fin k) :
    occ (Function.update a t j) r + (if a t = r then 1 else 0) =
      occ a r + (if j = r then 1 else 0) := by
  let A := Finset.univ.erase t
  have he : A.filter (fun u => Function.update a t j u = r) = A.filter (fun u => a u = r) := by
    apply Finset.filter_congr
    intro u hu
    rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  have ha : t ∉ A := Finset.not_mem_erase _ _
  have ht : (Finset.univ : Finset (Fin s)) = insert t A := (Finset.insert_erase
    (Finset.mem_univ _)).symm
  unfold occ marks
  rw [ht,Finset.filter_insert,Finset.filter_insert,he,Function.update_self]
  split_ifs <;> simp only [Finset.card_insert_of_not_mem (show t ∉ A.filter
    (fun u => a u = r) by simp [ha])] <;> omega

theorem occ_transfer {t : Fin s} (ht : a t = i) (hij : i ≠ j) :
    occ (Function.update a t j) i + 1 = occ a i ∧
    occ (Function.update a t j) j = occ a j + 1 := by
  constructor
  · simpa [ht,hij.symm] using occ_move a t j i
  · simpa [ht,hij] using occ_move a t j j

end FQHEResearch.SingleHole
