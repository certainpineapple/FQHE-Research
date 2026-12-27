import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries

variable {R : Type} [CommRing R] {n m : ℕ} {p q : PowerSeries R}

def Capped (p : PowerSeries R) (n : ℕ) : Prop := ∀ k, n < k → coeff R k p = 0

lemma Capped.mono (hp : Capped p n) (h : n ≤ m) : Capped p m :=
  fun k hk => hp k (h.trans_lt hk)

lemma Capped.mul (hp : Capped p n) (hq : Capped q m) : Capped (p * q) (n + m) := by
  intro k hk
  rw [coeff_mul]
  refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
  change coeff R i p * coeff R j q = 0
  have h : i + j = k := mem_antidiagonal.mp hij
  by_cases hi : n < i
  · rw [hp _ hi, zero_mul]
  · rw [hq _ (by omega), mul_zero]

lemma capped_C (x : R) : Capped (C R x) 0 := by
  rintro (_ | k) hk
  · omega
  exact coeff_succ_C

lemma capped_one : Capped (1 : PowerSeries R) 0 := by
  simpa using capped_C (1 : R)

lemma Capped.pow (hp : Capped p n) (m : ℕ) : Capped (p ^ m) (n * m) := by
  induction m with
  | zero => simpa using (capped_one (R := R))
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

lemma capped_prod {ι : Type} (s : Finset ι) (f : ι → PowerSeries R) (d : ι → ℕ)
    (h : ∀ i ∈ s, Capped (f i) (d i)) : Capped (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (capped_one (R := R))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def forward (x : R) : PowerSeries R := 1 - X * C R x
def back (x : R) : PowerSeries R := mk fun k => x ^ k

@[simp] lemma coeff_back (x : R) (k : ℕ) : coeff R k (back x) = x ^ k := coeff_mk _ _

lemma forward_back (x : R) : forward x * back x = 1 := by
  unfold forward
  rw [sub_mul, one_mul, mul_assoc]
  ext k
  cases k with
  | zero => simp [back]
  | succ k =>
    rw [map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_back, coeff_back, pow_succ']
    simp

lemma capped_forward (x : R) : Capped (forward x) 1 := by
  rintro (_ | k) hk
  · omega
  cases k with
  | zero => omega
  | succ k =>
    rw [forward, map_sub, coeff_succ_X_mul, coeff_succ_C]
    simp

lemma capped_back_pow {x : R} (hx : x ^ (n + 1) = 0) (r : ℕ) :
    Capped (back x ^ r) n := by
  intro k hk
  have hp : back x ^ r = ∏ _i ∈ range r, back x := by simp
  rw [hp, coeff_prod]
  refine sum_eq_zero fun l hl => ?_
  simp only [coeff_back, Finset.prod_pow_eq_pow_sum]
  have hs := (Finset.mem_finsuppAntidiag.mp hl).1
  rw [hs]
  exact pow_eq_zero_of_le hk hx

end FQHEResearch.LaughlinE04
