import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Expo (n : ℕ) := Fin n →₀ ℕ

variable {n : ℕ} {R : Type} [CommRing R]

def deltaAt (x : Fin n → R) : R :=
  ∏ i, ∏ j ∈ Ioi i, (x j - x i)

def delta (n : ℕ) : P n := deltaAt X

theorem map_deltaAt {S : Type} [CommRing S] (f : R →+* S) (x : Fin n → R) :
    f (deltaAt x) = deltaAt (f ∘ x) := by
  simp [deltaAt, map_prod]

theorem delta_ne (n : ℕ) : delta n ≠ 0 := by
  unfold delta deltaAt
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j h
  exact sub_ne_zero.mpr (X_injective.ne (mem_Ioi.mp h).ne')

theorem pairCount (n : ℕ) : ∑ i : Fin n, (Ioi i).card = n.choose 2 := by
  simp_rw [Fin.card_Ioi]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have h (i : Fin n) : n - 1 - (n - (i.val + 1)) = i.val := by omega
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

theorem delta_homogeneous (n m : ℕ) :
    (delta n ^ m).IsHomogeneous (m * n.choose 2) := by
  rw [mul_comm]
  apply IsHomogeneous.pow
  rw [← pairCount]
  apply IsHomogeneous.prod
  intro i _
  have h := IsHomogeneous.prod (Ioi i)
    (fun j => (X j - X i : P n)) (fun _ => 1)
    (fun j _ => (isHomogeneous_X ℝ _).sub (isHomogeneous_X ℝ _))
  simpa using h

theorem pair_dvd {i j : Fin n} (h : i < j) (m : ℕ) :
    (X j - X i : P n) ^ m ∣ delta n ^ m := by
  apply pow_dvd_pow_of_dvd
  unfold delta deltaAt
  exact (dvd_prod_of_mem (fun j => (X j - X i : P n)) (mem_Ioi.mpr h)).trans
    (dvd_prod_of_mem (fun i => ∏ j ∈ Ioi i, (X j - X i : P n)) (mem_univ i))

theorem support_mul_split {p q : P n} {e : Expo n} (he : e ∈ (p * q).support) :
    ∃ i ∈ p.support, ∃ j ∈ q.support, i + j = e := by
  exact Finset.mem_add.mp (support_mul _ _ he)

theorem edge_bound (i j : Fin n) (m : ℕ) {e : Expo n}
    (he : e ∈ ((X j - X i : P n) ^ m).support) : m ≤ e i + e j := by
  induction m generalizing e with
  | zero => omega
  | succ m ih =>
    rw [pow_succ] at he
    obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_split he
    have h := ih hu
    simp only [Finsupp.add_apply]
    have hv' : v = Finsupp.single j 1 ∨ v = Finsupp.single i 1 := by
      by_contra! h'
      simp [mem_support_iff, coeff_sub, MvPolynomial.X, coeff_monomial, Ne.symm h'.1, Ne.symm h'.2] at hv
    rcases hv' with rfl | rfl <;> rw [Finsupp.single_eq_same] <;> omega

/-- No two vertices can carry fewer than r powers in a monomial of Δ^(2r−1). -/
theorem delta_pair_bound {m : ℕ} {e : Expo n} (he : e ∈ (delta n ^ m).support)
    (i j : Fin n) (hij : i < j) : m ≤ e i + e j := by
  obtain ⟨q,h⟩ := pair_dvd hij m
  rw [h] at he
  obtain ⟨u, hu, v, _, rfl⟩ := support_mul_split he
  have := edge_bound i j m hu
  simp only [Finsupp.add_apply]
  omega

end FQHEResearch.LaughlinE04
