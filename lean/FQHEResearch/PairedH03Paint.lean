import FQHEResearch.PairedH03Arrows

/-! The ordinary lift before symmetrizing. Its parameter is t/2−1.
All expressions are polynomial, including the entries with omitted
differences, and commute with specialization. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

def rowProd (x : I → R) (V : Finset I) (i : I) :=
  ∏ j ∈ V, (x i-x j)

def red (x : I → R) (A : Finset I) :=
  ∏ i ∈ A, rowProd x (A.erase i) i

def blueRow (h : R) (x : I → R) (U B : Finset I) (i j : I) :=
  (if j ∈ B then h else 1) * rowProd x ((U.erase i).erase j) i

def blueTerm (h : R) (x : I → R) (U B D : Finset I) (p : I → I) :=
  ∏ i ∈ D, blueRow h x U B i (p i)

def blue (h : R) (x : I → R) (U B D : Finset I) :=
  ∑ p ∈ arrows D U, blueTerm h x U B D p

def paint (h : R) (x : I → R) (U B : Finset I) :=
  red x (U \ B) * blue h x U B B

def monomial (h : R) (x : I → R) (U B : Finset I) (p : I → I) :=
  red x (U \ B) * blueTerm h x U B B p

theorem paint_eq (h : R) (x : I → R) (U B : Finset I) :
    paint h x U B = ∑ p ∈ arrows B U, monomial h x U B p := by
  simp only [paint,blue,mul_sum,monomial]

theorem paint_map {L : Type} [CommRing L] (f : R →+* L) (h : R) (x : I → R) :
    f (paint h x U B) = paint (f h) (f ∘ x) U B := by
  simp [paint,red,blue,blueTerm,blueRow,rowProd,apply_ite f]

omit [Fintype I] in
theorem red_zero {x : I → R} {A : Finset I} {i j : I} (hi : i ∈ A) (hj : j ∈ A)
    (hne : i ≠ j) (he : x i = x j) : red x A = 0 := by
  apply prod_eq_zero hi
  apply prod_eq_zero (mem_erase.mpr ⟨hne.symm,hj⟩)
  exact sub_eq_zero.mpr he

omit [Fintype I] in
theorem blue_zero {x : I → R} {i j : I} (h : R) (B : Finset I) (hi : i ∈ D) (hj : j ∈ U)
    (hne : i ≠ j) (he : x i = x j) (hp : p i ≠ j) :
    blueTerm h x U B D p = 0 := by
  apply prod_eq_zero hi
  unfold blueRow
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_erase.mpr ⟨hp.symm,mem_erase.mpr ⟨hne.symm,hj⟩⟩)
  exact sub_eq_zero.mpr he

theorem both_blue {x : I → R} {i j : I} (h : R) (hB : B ⊆ U) (hi : i ∈ B) (hj : j ∈ B)
    (hne : i ≠ j) (he : x i = x j) : paint h x U B = 0 := by
  rw [paint]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p hp
  by_cases h' : p i = j
  · have hn := ((arrows_iff.mp hp).1 i hi).2.2
    rw [h'] at hn
    exact blue_zero h B hj (hB hi) hne.symm he.symm hn
  exact blue_zero h B hi (hB hj) hne he h'

end FQHEResearch.PairedH03.Graph
