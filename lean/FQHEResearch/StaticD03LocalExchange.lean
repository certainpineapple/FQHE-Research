import FQHEResearch.StaticD03Swap
import FQHEResearch.StaticD03Labelled
import Mathlib.Data.Fintype.Perm

/-! Return from the oriented-slot description to the original i < j
convention and unnormalized occupation coordinates. -/

namespace FQHEResearch.StaticD03.Sphere
noncomputable section

variable {s : ℕ}

theorem orientations (f : Fin s → Fin s → ℝ) (h : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) / 2 = ∑ e : StaticD01.Pair s, f e.val.1 e.val.2 := by
  let F (i j : Fin s) := if i < j then f i j else 0
  have he (i j : Fin s) : f i j = F i j + F j i := by
    rcases lt_trichotomy i j with h'|rfl|h'
    · simp [F, h', not_lt_of_ge h'.le]
    · simp [F, hd]
    · simp [F, h', not_lt_of_ge h'.le, h i j]
  have hf : ∑ i, ∑ j, F i j = ∑ e : StaticD01.Pair s, f e.val.1 e.val.2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin s × Fin s => e.1 < e.2))
      (fun _ => by simp) (fun e => f e.1 e.2), Finset.sum_filter, Fintype.sum_prod_type]
  calc
    _ = ((∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i) / 2 := by
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by rw [Finset.sum_comm (f := fun i j => F j i), hf]; ring

def localK (p : ℕ) (t : ℝ) (x y : Chart.Pair) := Chart.contact p x y t
def localG (t : ℝ) (x : Chart.Orb) := Chart.normSq x t

theorem local_label (p : ℕ) (t : ℝ) (x y : Chart.Word s) :
    labelled (localG t) (localK p t) x y = Chart.labelled p x y t := by
  have he (i j) : piece (localG t) (localK p t) x y i j =
      piece (localG t) (localK p t) x y j i := by
    have hc : localK p t (x j,x i) (y j,y i) = localK p t (x i,x j) (y i,y j) :=
      Chart.contact_flip p (x i,x j) (y i,y j) t
    simp only [piece, hc, other, or_comm, eq_comm]
  rw [labelled, orientations _ he (fun i => if_pos rfl)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [piece, if_neg e.property.ne]
  rfl

theorem local_sum (p : ℕ) (t : ℝ) (x y : Chart.Word s) :
    signedSum p (labelled (localG t) (localK p t)) x y = Chart.entry p x y t := by
  rw [← occupation_eq p (labelled_invariant _ _)]
  simp only [occupation, Fintype.card_perm, Fintype.card_fin, local_label]
  rfl

end
end FQHEResearch.StaticD03.Sphere