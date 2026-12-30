import FQHEResearch.StaticD03WorldMetric
import FQHEResearch.StaticD03LocalCut

/-! The matrix of an embedded cluster, for a fixed finite list of
orbitals. All statements are equalities eventually in the flux. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

variable {s d : ℕ}

theorem idle_eventual (q : Bool) (x y : Orb) : ∀ᶠ N : ℕ in atTop,
    idle (worldG N) (place N q x) (place N q y) = idle (localG (1/N)) x y := by
  filter_upwards [place_eventual q x, left_eventual x, left_eventual y] with N h hx hy
  have he : place N q x = place N q y ↔ x = y := by
    cases q
    · exact mirror_inj hx.1 hy.1
    · exact Iff.rfl
  simp only [idle, worldG, if_pos h.1, he, h.2.2, localG]

theorem overlap_local (l : ℕ) (q : Bool) (x y : Word s) :
    ∀ᶠ N : ℕ in atTop, signedSum (l+1) (overlap (worldG N))
      (place N q ∘ x) (place N q ∘ y) = signedSum (l+1) (overlap (localG (1/N))) x y := by
  have hi : ∀ᶠ N : ℕ in atTop, ∀ i j,
      idle (worldG N) (place N q (x i)) (place N q (y j)) = idle (localG (1/N)) (x i) (y j) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => idle_eventual q _ _
  filter_upwards [hi] with N h
  simp only [signedSum, overlap, Function.comp_apply, h]

theorem labelled_local (p A B : ℕ) (q : Bool) (x y : Word s) (hx : Weight d x)
    (hc : d+s = cap A B q) : ∀ᶠ N : ℕ in atTop,
    labelled (worldG N) (partK p N A B true) (place N q ∘ x) (place N q ∘ y) =
      labelled (localG (1/N)) (localK p (1/N)) x y := by
  let f (N : ℕ) := piece (worldG N) (partK p N A B true) (place N q ∘ x) (place N q ∘ y)
  let g (N : ℕ) := piece (localG (1/N)) (localK p (1/N)) x y
  have hf : ∀ᶠ N : ℕ in atTop, ∀ i j, f N i j = g N i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ => by simp [f, g, piece, hij]
    have hi : ∀ᶠ N : ℕ in atTop, ∀ k, idle (worldG N) (place N q (x k))
        (place N q (y k)) = idle (localG (1/N)) (x k) (y k) :=
      eventually_all.mpr fun _ => idle_eventual _ _ _
    have hm := part_local p A B q (x i,x j) (y i,y j) ((momentum_bound hx hij).trans_eq hc)
    filter_upwards [hi,hm] with N he ht
    unfold f g piece
    rw [if_neg hij,if_neg hij]
    exact congrArg₂ (· * ·) ht.1
      (Finset.prod_congr rfl fun k _ => by simp only [other, Function.comp_apply, he])
  filter_upwards [hf] with N h
  exact congrArg (· / (2:ℝ)) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j)

theorem entry_local (p A B : ℕ) (q : Bool) (x y : Word s) (hx : Weight d x)
    (hc : d+s = cap A B q) : ∀ᶠ N : ℕ in atTop,
    entry p (worldG N) (partK p N A B true) (place N q ∘ x) (place N q ∘ y) =
      Chart.entry p x y (1/N) := by
  have hh := eventually_all.mpr fun σ : Equiv.Perm (Fin s) =>
    labelled_local p A B q x (y ∘ σ) hx hc
  filter_upwards [hh] with N h
  rw [entry, occupation_eq p (labelled_invariant _ _), ← local_sum]
  exact Finset.sum_congr rfl fun σ _ => congrArg (character p σ * ·) (h σ)

end
end FQHEResearch.StaticD03.Sphere