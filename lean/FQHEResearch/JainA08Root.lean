import FQHEResearch.JainA08SqueezeDefs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! Paper I, §21. The all-R root, indexed from zero. The endpoint
correction is included before subtracting the unit shift of each row. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Root
open FQHEResearch.JainA08Squeeze

def flux (n p : ℕ) : ℕ := p * (2*n - 1) + n - 2

/-- Correction to the k-particle prefix in Eq. (sq:end). -/
def correction (n k : ℕ) : ℕ :=
  if k = 1 ∨ k + 1 = 2*n then 1 else 0

/-- Each orbital is the difference of two consecutive corrected prefixes.
The three pair formulas below identify these orbitals with Eq. (sq:root). -/
def root (n p : ℕ) (i : Fin (2*n)) : ℕ :=
  p*i.val + (i.val + 1)/2 + correction n (i.val + 1) - (1 + correction n i.val)

variable {n p : ℕ}

private theorem root_shift (hn : 2 ≤ n) (hp : 1 ≤ p) (i : Fin (2*n)) :
    root n p i + 1 + correction n i.val =
      p*i.val + (i.val + 1)/2 + correction n (i.val + 1) := by
  have hmul : i.val ≤ p*i.val := Nat.le_mul_of_pos_left _ hp
  unfold root correction
  split_ifs <;> omega

theorem root_first_pair (hn : 2 ≤ n) (hp : 1 ≤ p) :
    root n p ⟨0, by omega⟩ = 0 ∧ root n p ⟨1, by omega⟩ = p - 1 := by
  have ha := root_shift hn hp ⟨0, by omega⟩
  have hb := root_shift hn hp ⟨1, by omega⟩
  simp only [Nat.mul_zero, Nat.mul_one, correction] at ha hb
  split_ifs at ha hb <;> omega

theorem root_inner_pair (hn : 2 ≤ n) (hp : 1 ≤ p) {j : ℕ}
    (hj : 1 ≤ j) (hjn : j + 2 ≤ n) :
    root n p ⟨2*j, by omega⟩ = (2*p+1)*j - 1 ∧
      root n p ⟨2*j+1, by omega⟩ = (2*p+1)*j + p := by
  have ha := root_shift hn hp ⟨2*j, by omega⟩
  have hb := root_shift hn hp ⟨2*j+1, by omega⟩
  have h₀ : correction n (2*j) = 0 := if_neg (by omega)
  have h₁ : correction n (2*j+1) = 0 := if_neg (by omega)
  have h₂ : correction n (2*j+1+1) = 0 := if_neg (by omega)
  simp only [h₀, h₁, h₂, Nat.mul_add, Nat.mul_one] at ha hb
  rw [show (2*p+1)*j = p*(2*j) + j by ring]
  omega

theorem root_last_pair (hn : 2 ≤ n) (hp : 1 ≤ p) :
    root n p ⟨2*n-2, by omega⟩ = flux n p - p + 1 ∧
      root n p ⟨2*n-1, by omega⟩ = flux n p := by
  have ha := root_shift hn hp ⟨2*n-2, by omega⟩
  have hb := root_shift hn hp ⟨2*n-1, by omega⟩
  have h₀ : correction n (2*n-2) = 0 := if_neg (by omega)
  have h₁ : correction n (2*n-1) = 1 := if_pos (by omega)
  have h₂ : correction n (2*n) = 0 := if_neg (by omega)
  simp only [show 2*n-2+1 = 2*n-1 by omega, show 2*n-1+1 = 2*n by omega,
    h₀, h₁, h₂] at ha hb
  have hmul : p*(2*n-2) + p = p*(2*n-1) := by
    rw [← Nat.mul_succ, show (2*n-2).succ = 2*n-1 by omega]
  unfold flux
  omega

private theorem root_order (hn : 2 ≤ n) (hp : 1 ≤ p)
    {i j : Fin (2*n)} (h : i < j) :
    root n p i ≤ root n p j ∧ (2 ≤ p → root n p i < root n p j) := by
  have hi := root_shift hn hp i
  have hj := root_shift hn hp j
  have hmul : p*i.val + p ≤ p*j.val := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left p h
  have hdiff : (i.val + 1)/2 + correction n (i.val + 1) + correction n j.val ≤
      (j.val + 1)/2 + 1 := by
    unfold correction
    split_ifs <;> omega
  omega

theorem root_legal (hn : 2 ≤ n) (hp : 1 ≤ p) : Legal (Even p) (root n p) := by
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (root_order hn hp h).1
  · rintro ⟨m, hm⟩ i j hij
    exact (root_order hn hp hij).2 (by omega)

theorem root_le_flux (hn : 2 ≤ n) (hp : 1 ≤ p) (i : Fin (2*n)) :
    root n p i ≤ flux n p := by
  have hi : i ≤ (⟨2*n-1, by omega⟩ : Fin (2*n)) := by
    change i.val ≤ 2*n-1
    omega
  exact ((root_legal hn hp).1 hi).trans (root_last_pair hn hp).2.le

private theorem prefix_succ {N : ℕ} (a : Fin N → ℕ) (k : ℕ) (hk : k < N) :
    prefixSum a (k+1) = prefixSum a k + a ⟨k, hk⟩ := by
  classical
  unfold prefixSum
  have he : (∑ i : Fin N, if i = ⟨k,hk⟩ then a i else 0) = a ⟨k,hk⟩ := by simp
  rw [← he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [show i = (⟨k,hk⟩ : Fin N) ↔ i.val = k from Fin.ext_iff]
  split_ifs <;> omega

/-- The shifted prefix minimum. The link to the determinant definition
is by reduction, with the row shift (i+1)/2. -/
def shiftedMinimum (p k : ℕ) : ℕ :=
  p * (∑ i ∈ Finset.range k, i) + ∑ i ∈ Finset.range k, (i + 1)/2

theorem shiftedMinimum_succ (p k : ℕ) :
    shiftedMinimum p (k+1) = shiftedMinimum p k + (p*k + (k+1)/2) := by
  simp only [shiftedMinimum, Finset.sum_range_succ, Nat.mul_add]
  omega

/-- Both endpoint corrections are retained in this identity, including
the prefixes at three particles for N=4 and five particles for N=6. -/
theorem prefix_root_exact (hn : 2 ≤ n) (hp : 1 ≤ p) {k : ℕ} (hk : k ≤ 2*n) :
    prefixSum (root n p) k + k = shiftedMinimum p k + correction n k := by
  induction k with
  | zero =>
    have hc : correction n 0 = 0 := if_neg (by omega)
    simp [prefixSum, shiftedMinimum, hc]
  | succ k ih =>
    rw [prefix_succ _ k hk, shiftedMinimum_succ]
    have h := root_shift hn hp ⟨k, hk⟩
    dsimp only at h
    have hi := ih (by omega)
    omega

theorem shiftedMinimum_even (p n : ℕ) :
    shiftedMinimum p (2*n) = n * (p*(2*n-1) + n) := by
  induction n with
  | zero => simp [shiftedMinimum]
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega, shiftedMinimum_succ, shiftedMinimum_succ, ih,
      show (2*n+1)/2 = n by omega, show (2*n+1+1)/2 = n+1 by omega, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      rw [show 2*m.succ-1 = 2*m+1 by omega]
      ring

theorem prefix_root_total (hn : 2 ≤ n) (hp : 1 ≤ p) :
    prefixSum (root n p) (2*n) = n * flux n p := by
  have h := prefix_root_exact hn hp (k := 2*n) le_rfl
  have hc : correction n (2*n) = 0 := if_neg (by omega)
  have hf : p*(2*n-1) + n = flux n p + 2 := by unfold flux; omega
  rw [shiftedMinimum_even, hc, hf, Nat.mul_add, Nat.mul_comm n 2] at h
  omega

theorem prefix_penultimate {N : ℕ} (a : Fin N → ℕ) (hN : 0 < N) :
    prefixSum a (N-1) + a ⟨N-1, by omega⟩ = ∑ i, a i := by
  have he := prefix_succ a (N-1) (by omega)
  rw [show N-1+1 = N by omega, prefix_total] at he
  exact he.symm

theorem prefix_root_penultimate (hn : 2 ≤ n) (hp : 1 ≤ p) :
    prefixSum (root n p) (2*n-1) + flux n p = n * flux n p := by
  have he := prefix_penultimate (root n p) (by omega)
  rw [(root_last_pair hn hp).2, ← prefix_total, prefix_root_total hn hp] at he
  exact he

theorem prefix_root_one (hn : 2 ≤ n) (hp : 1 ≤ p) :
    prefixSum (root n p) 1 = 0 := by
  rw [prefix_succ _ 0 (by omega), (root_first_pair hn hp).1]
  simp [prefixSum]

end FQHEResearch.JainA08Root
