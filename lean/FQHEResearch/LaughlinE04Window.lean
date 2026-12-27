import FQHEResearch.LaughlinE04Tail
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n m r L : ℕ}

def Fits (L : ℕ) (e : Expo n) : Prop := ∀ i, e i ≤ L

/-- The orbital cutoff is inclusive, so that a window has L+1 orbitals. -/
def erased (n L : ℕ) : Ideal (P n) where
  carrier := {p | ∀ e, Fits L e → coeff e p = 0}
  zero_mem' := by intro e _; simp
  add_mem' := by
    intro p q hp hq e he
    rw [coeff_add, hp e he, hq e he, add_zero]
  smul_mem' := by
    intro p q hq e he
    change coeff e (p * q) = 0
    rw [coeff_mul]
    refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
    have heq : i + j = e := mem_antidiagonal.mp hij
    subst e
    have hj : Fits L j := fun k => (Nat.le_add_left _ _).trans (he k)
    exact mul_eq_zero_of_right _ (hq j hj)

def silent (n m L : ℕ) : Ideal (P n) where
  carrier := {p | delta n ^ m * p ∈ erased n L}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change delta n ^ m * (p+q) ∈ erased n L
    rw [mul_add]
    exact Ideal.add_mem _ hp hq
  smul_mem' := by
    intro p q hq
    change delta n ^ m * (p*q) ∈ erased n L
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ hq

abbrev Window (n m L : ℕ) := P n ⧸ silent n m L
def readout (n m L : ℕ) : P n →ₐ[ℝ] Window n m L := Ideal.Quotient.mkₐ ℝ _

theorem readout_zero {p : P n} : readout n m L p = 0 ↔
    ∀ e, Fits L e → coeff e (delta n ^ m * p) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

def g (n r k : ℕ) : P n := PowerSeries.coeff (P n) k (complete X r)

theorem cutoff (hn : 0 < n) (hm : m + 1 = 2 * r) {k : ℕ} (hk : L < k + r * (n - 1)) :
    readout n m L (g n r k) = 0 := by
  let f := Ideal.Quotient.mk (erased n L)
  let x := fun i => f (X i)
  have hx (i) : x i ^ (L + 1) = 0 := by
    rw [show x i = f (X i) from rfl, ← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro e he
    rw [coeff_X_pow, if_neg]
    rintro rfl
    have := he i
    simp at this
  have hb (i) : PowerSeries.map f (back (X i)) = back (x i) := by
    ext j
    rw [PowerSeries.coeff_map, coeff_back, coeff_back, map_pow]
  have hg : f (g n r k) = PowerSeries.coeff _ k (complete x r) := by
    rw [g, ← PowerSeries.coeff_map]
    simp only [complete, map_prod, map_pow, hb]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change delta n ^ m * g n r k ∈ erased n L
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (delta n ^ m * g n r k) = 0
  rw [map_mul, hg, map_pow, delta, map_deltaAt]
  exact cutoff_nil x hx hn hm hk

end FQHEResearch.LaughlinE04
