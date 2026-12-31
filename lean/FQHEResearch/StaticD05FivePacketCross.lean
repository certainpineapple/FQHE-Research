import FQHEResearch.StaticD05FivePacketBase
import FQHEResearch.JainA05RowPermutation
import Mathlib.Data.Finset.Prod

/-! Actual oriented cross-cluster Vandermonde and the shuffle sign.
No choice of an ordering within either cluster is needed. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

private abbrev E := Fin 5 × Fin 5
private def orderedEdges : Finset E := Finset.univ.filter fun e => e.1 < e.2

private def crossEdges (A : Finset (Fin 5)) : Finset E :=
  orderedEdges.filter fun e => ¬ (e.1 ∈ A ↔ e.2 ∈ A)

private def orientedEdges (A : Finset (Fin 5)) : Finset E :=
  A ×ˢ Aᶜ

private def orient (A : Finset (Fin 5)) (e : E) : E :=
  if e.1 ∈ A then e else e.swap

private def sortEdge (e : E) : E := if e.1 < e.2 then e else e.swap

private def edgePoly (e : E) : P 5 := X e.2 - X e.1

private def edgeSign (A : Finset (Fin 5)) (e : E) : ℂ :=
  if e.1 ∈ A then 1 else -1

def fiveCross (A : Finset (Fin 5)) : P 5 :=
  ∏ e ∈ orientedEdges A, edgePoly e

def fiveShuffle (A : Finset (Fin 5)) : ℂ :=
  ∏ e ∈ crossEdges A, edgeSign A e

private theorem cross_mem {A : Finset (Fin 5)} {e : E} :
    e ∈ crossEdges A ↔ e.1 < e.2 ∧ ¬ (e.1 ∈ A ↔ e.2 ∈ A) := by
  simp [crossEdges,orderedEdges]

private theorem oriented_mem {A : Finset (Fin 5)} {e : E} :
    e ∈ orientedEdges A ↔ e.1 ∈ A ∧ e.2 ∉ A := by
  simp [orientedEdges]

private theorem orient_mem (A : Finset (Fin 5)) (e : E) (he : e ∈ crossEdges A) :
    orient A e ∈ orientedEdges A := by
  obtain ⟨hlt,h⟩ := cross_mem.mp he
  rw [oriented_mem]
  by_cases hi : e.1 ∈ A
  · have hj : e.2 ∉ A := fun hj => h (iff_of_true hi hj)
    simpa [orient,hi] using And.intro hi hj
  · have hj : e.2 ∈ A := by
      by_contra hn
      exact h (iff_of_false hi hn)
    simpa [orient,hi] using And.intro hj hi

private theorem sort_mem (A : Finset (Fin 5)) (e : E) (he : e ∈ orientedEdges A) :
    sortEdge e ∈ crossEdges A := by
  obtain ⟨hi,hj⟩ := oriented_mem.mp he
  have hne : e.1 ≠ e.2 := fun hh => hj (hh ▸ hi)
  rw [cross_mem]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [sortEdge,hlt] using
      And.intro hlt (show ¬ (e.1 ∈ A ↔ e.2 ∈ A) from fun h => hj (h.mp hi))
  · have hn : ¬ e.1 < e.2 := not_lt_of_ge hgt.le
    simpa [sortEdge,hn] using
      And.intro hgt (show ¬ (e.2 ∈ A ↔ e.1 ∈ A) from fun h => hj (h.mpr hi))

private theorem sort_orient (A : Finset (Fin 5)) (e : E) (he : e ∈ crossEdges A) :
    sortEdge (orient A e) = e := by
  have hlt := (cross_mem.mp he).1
  have hn : ¬ e.2 < e.1 := not_lt_of_ge hlt.le
  by_cases hi : e.1 ∈ A <;> simp [orient,sortEdge,hi,hlt,hn]

private theorem orient_sort (A : Finset (Fin 5)) (e : E) (he : e ∈ orientedEdges A) :
    orient A (sortEdge e) = e := by
  obtain ⟨hi,hj⟩ := oriented_mem.mp he
  by_cases hlt : e.1 < e.2 <;> simp [orient,sortEdge,hlt,hi,hj]

theorem five_cross_sign (A : Finset (Fin 5)) :
    fiveCross A = C (fiveShuffle A) * ∏ e ∈ crossEdges A, edgePoly e := by
  unfold fiveCross fiveShuffle
  rw [map_prod,← Finset.prod_mul_distrib]
  symm
  apply Finset.prod_nbij' (orient A) sortEdge
  · exact orient_mem A
  · exact sort_mem A
  · exact sort_orient A
  · exact orient_sort A
  · intro e he
    by_cases hi : e.1 ∈ A <;> simp [orient,edgeSign,edgePoly,hi] <;> ring

theorem five_shuffle_sq (A : Finset (Fin 5)) : fiveShuffle A ^ 2 = 1 := by
  rw [fiveShuffle,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro e he
  by_cases h : e.1 ∈ A <;> simp [edgeSign,h]

theorem five_cross_nonzero (A : Finset (Fin 5)) : fiveCross A ≠ 0 := by
  letI : NoZeroDivisors (P 5) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 5
  unfold fiveCross
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  obtain ⟨hi,hj⟩ := oriented_mem.mp he
  exact sub_ne_zero.mpr (fun h => hj ((MvPolynomial.X_injective h.symm) ▸ hi))

theorem five_base_cross_factor (A : Finset (Fin 5)) :
    C (fiveShuffle A) * fivePacketBase A 1 * fiveCross A =
      (chargedVandermonde : P 5) := by
  have hI : fiveInternal A = orderedEdges.filter (fun e => e.1 ∈ A ↔ e.2 ∈ A) := by
    ext e
    simp [fiveInternal,orderedEdges,and_assoc]
  have hprod : (∏ e ∈ fiveInternal A, edgePoly e) *
      (∏ e ∈ crossEdges A, edgePoly e) = (chargedVandermonde : P 5) := by
    rw [hI,crossEdges,Finset.prod_filter_mul_prod_filter_not] <;> rfl
  have hs : C (fiveShuffle A) * C (fiveShuffle A) = (1 : P 5) := by
    rw [← map_mul,← pow_two,five_shuffle_sq,map_one]
  have hb : fivePacketBase A 1 = ∏ e ∈ fiveInternal A, edgePoly e := by
    simp [fivePacketBase,edgePoly]
  rw [hb,five_cross_sign]
  calc
    _ = (C (fiveShuffle A) * C (fiveShuffle A)) *
      ((∏ e ∈ fiveInternal A, edgePoly e) * ∏ e ∈ crossEdges A, edgePoly e) := by ring
    _ = _ := by rw [hs,one_mul,hprod]

end
end FQHEResearch.StaticD05
