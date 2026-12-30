import FQHEResearch.LaughlinE03Rigid
import FQHEResearch.LaughlinE03Vanish
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A finite determinant for the transformed kernel. Rows are numbered
by the two particle families. Columns are read in increasing degree. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Equiv Sum PowerSeries

abbrev Q (s m : ℕ) := P ⧸ I s m

def bar (s m : ℕ) : P →ₐ[ℂ] Q s m := Ideal.Quotient.mkₐ ℂ (I s m)

def label (s m : ℕ) (i : ℕ) := bar s m (z s i)

def diag (s : ℕ) (v : Fin s → ℕ) : ℂ := ∏ r, ((2*r.val+3 : ℕ) - (v r : ℂ))

def powerRow (s a : ℕ) {R : Type*} [CommRing R] (r : Fin s) (j : ℕ) : PowerSeries R :=
  if r.val ≤ j ∧ j-r.val ≤ a then
    (((2*r.val+3 : ℕ) : PowerSeries R) - ((j-r.val : ℕ) : PowerSeries R)) *
      X ^ weight s a (j-r.val)
  else 0

def lowerRow (s m : ℕ) (i j : ℕ) : PowerSeries (Q s m) :=
  if i ≤ j ∧ j-i ≤ s then C _ (label s m (j-i)) else 0

def grid (s a m : ℕ) :
    Matrix (Fin s ⊕ Fin a) (Fin s ⊕ Fin a) (PowerSeries (Q s m)) :=
  Matrix.of fun i j =>
    match i with
    | inl r => powerRow s a r (finSumFinEquiv j).val
    | inr l => lowerRow s m l.val (finSumFinEquiv j).val

variable {s a : ℕ}

abbrev assignment (σ : Perm (Fin s ⊕ Fin a)) :=
  σ.trans (finSumFinEquiv : Fin s ⊕ Fin a ≃ Fin (s+a))

def term (m : ℕ) (σ : Perm (Fin s ⊕ Fin a)) : PowerSeries (Q s m) :=
  ((Perm.sign σ : ℤ) : PowerSeries (Q s m)) * ∏ i, grid s a m i (σ i)

theorem grid_det (s a m : ℕ) : (grid s a m).det = ∑ σ : Perm (Fin s ⊕ Fin a), term m σ := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

structure Fits (e : Fin s ⊕ Fin a ≃ Fin (s+a)) : Prop extends Admissible e where
  top_le : ∀ r, topShift e r ≤ a
  bot_le : ∀ i, botShift e i ≤ s

theorem fit_term {m : ℕ} {σ : Perm (Fin s ⊕ Fin a)} (h : term m σ ≠ 0) :
    Fits (assignment σ) := by
  have hn (i) : grid s a m i (σ i) ≠ 0 := by
    intro he
    exact h (by rw [term, Finset.prod_eq_zero (Finset.mem_univ i) he, mul_zero])
  have ht (r : Fin s) : r.val ≤ (assignment σ (inl r)).val ∧ topShift (assignment σ) r ≤ a := by
    by_contra hh
    exact hn (inl r) (if_neg hh)
  have hb (i : Fin a) : i.val ≤ (assignment σ (inr i)).val ∧ botShift (assignment σ) i ≤ s := by
    by_contra hh
    exact hn (inr i) (if_neg hh)
  exact ⟨⟨fun r => (ht r).1,fun i => (hb i).1⟩,fun r => (ht r).2,fun i => (hb i).2⟩

end FQHEResearch.LaughlinE03