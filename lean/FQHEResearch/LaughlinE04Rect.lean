import FQHEResearch.LaughlinE04Window
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

variable {n u d : ℕ}

/-- Partitions are recorded by weakly decreasing row lengths, padded with zeros. -/
abbrev Rect (n u d : ℕ) := {f : Fin n → ℕ // Antitone f ∧ (∀ i, f i ≤ u) ∧ ∑ i, f i = d}

def rows (t : Rect n u d) : Fin n → ℕ := t.val

theorem rows_injective : Function.Injective (rows (n := n) (u := u) (d := d)) :=
  fun _ _ h => Subtype.ext h

instance : Fintype (Rect n u d) :=
  Fintype.ofInjective (fun (t : Rect n u d) (i : Fin n) => (⟨rows t i, Nat.lt_succ_of_le (t.property.2.1 i)⟩ : Fin (u+1)))
    (by
      intro s t h
      apply rows_injective
      exact funext (fun i => congrArg Fin.val (congrFun h i)))

theorem sort_rows (e : Fin n → ℕ) (h : ∀ i, e i ≤ u) (hd : ∑ i, e i = d) :
    ∃ (t : Rect n u d) (σ : Equiv.Perm (Fin n)), rows t = e ∘ σ := by
  let f := fun i => OrderDual.toDual (e i)
  let σ := Tuple.sort f
  have hs : Antitone (e ∘ σ) := fun _ _ hij => Tuple.monotone_sort f hij
  exact ⟨⟨e ∘ σ, hs, fun i => h _, (Equiv.sum_comp σ e).trans hd⟩, σ, rfl⟩

/-- The exponent of the elementary symmetric function e_{i+1} is the number
of columns of height i+1. -/
def columns (t : Rect n u d) : Expo n :=
  Finsupp.equivFunOnFinite.symm (Fin.invAccumulate n n (rows t))

theorem columns_sum (t : Rect n u d) (i : Fin n) :
    ∑ j : Fin n with i.val ≤ j.val, columns t j = rows t i :=
  congrFun (Fin.accumulate_invAccumulate (le_refl n) t.property.1) i

theorem columns_injective : Function.Injective (columns (n := n) (u := u) (d := d)) := by
  intro s t h
  apply rows_injective
  funext i
  rw [← columns_sum, ← columns_sum, h]

theorem column_count (t : Rect n u d) : ∑ j, columns t j ≤ u := by
  by_cases hn : 0 < n
  · have he := columns_sum t ⟨0,hn⟩
    simp at he
    exact he.le.trans (t.property.2.1 _)
  · haveI : IsEmpty (Fin n) := ⟨fun i => hn (Nat.zero_lt_of_lt i.isLt)⟩
    simp

theorem column_weight (t : Rect n u d) :
    ∑ j : Fin n, (j.val + 1) * columns t j = d := by
  have h (j : Fin n) : ∑ i : Fin n with i.val ≤ j.val, columns t j =
      (j.val+1) * columns t j := by
    have h' : univ.filter (fun i : Fin n => i.val ≤ j.val) = Iic j := by
      ext i; rw [mem_filter, mem_Iic, and_iff_right (mem_univ _)]; rfl
    rw [h']
    simp
  simp_rw [← h, sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter, columns_sum]
  exact t.property.2.2

theorem rectangle_area (t : Rect n u d) : d ≤ n*u := by
  rw [← t.property.2.2]
  simpa using sum_le_sum (s := univ) (fun i _ => t.property.2.1 i)

end FQHEResearch.LaughlinE04
