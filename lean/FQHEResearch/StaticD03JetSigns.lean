import FQHEResearch.StaticD03WordWave

/-! Holomorphic coefficient of a displaced monomial. -/

namespace FQHEResearch.StaticD03.Chart
open Plane Polynomial
noncomputable section

variable {n : ℕ}

theorem shifted_power {R : Type} [CommRing R] (w z : R) (a k : ℕ) :
    ((C w + C z * X)^a).coeff k = (a.choose k : R) * z^k * w^(a-k) := by
  rw [add_comm, add_pow, finset_sum_coeff]
  simp only [mul_pow, ← map_pow, ← Polynomial.C_eq_natCast, coeff_mul_C, coeff_C_mul,
    coeff_X_pow]
  by_cases hk : k ≤ a
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · simp
      ring
    · intro i _ hi
      simp [hi, Ne.symm hi]
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < k), Nat.cast_zero, zero_mul, zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ≠ k := by have := Finset.mem_range.mp hi; omega
    simp [hn, Ne.symm hn]

theorem shifted_product (w : P n) (a b k : ℕ) :
    ((C w - X)^a * (C w + X)^b).coeff k = scalar (signs a b k) * w^(a+b-k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, signs, map_sum,
    Finset.sum_mul]
  have he (m j : ℕ) (z : P n) := shifted_power w z m j
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := he a j (-1)
  have h₂ := he b (k-j) 1
  simp only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg, one_pow, mul_one] at h₁ h₂
  rw [h₁, h₂]
  by_cases ha : j ≤ a
  · by_cases hb : k-j ≤ b
    · have := Finset.mem_range.mp hj
      rw [show a+b-k = a-j+(b-(k-j)) by omega, pow_add]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show b < k-j by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show a < j by omega)]

def center (i j : Fin (n+1)) := MvPolynomial.X i + offset i j

theorem displace_scalar (i j : Fin (n+1)) (x : ℝ) :
    displace i j (scalar x) = C (scalar x) := by
  simp [scalar, displace]

theorem displace_atom {i j : Fin (n+1)} (h : i ≠ j)
    (u v : Orb) (a b : Bool) (k : ℕ) :
    (displace i j (atom i u a * atom j v b)).coeff k =
      scalar (c u a * c v b * signs (top u a) (top v b) k) *
        center i j ^ (top u a + top v b - k) := by
  have hi : displace i j (MvPolynomial.X i) = C (center i j) - X := by
    simp [displace, shift, center]
  have hj : displace i j (MvPolynomial.X j) = C (center i j) + X := by
    simp [displace, shift, center, same_center, Ne.symm h]
  unfold atom
  simp only [map_mul, map_pow, displace_scalar, hi, hj]
  rw [mul_mul_mul_comm, ← map_mul, coeff_C_mul, shifted_product]
  simp only [mul_assoc]

end
end FQHEResearch.StaticD03.Chart

/-! Pull the spectator monomials out of pair displacement. -/

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {n : ℕ} {i j : Fin (n+1)} {ι : Type} [Fintype ι]

def outside (i j : Fin (n+1)) := (Finset.univ.erase i).erase j

def background (i j : Fin (n+1)) (u : Word (n+1)) (b : Pattern (n+1)) : P (n+1) :=
  ∏ r ∈ outside i j, atom r (u r) (b r)

theorem background_displace (i j : Fin (n+1)) (u : Word (n+1)) (b : Pattern (n+1)) :
    displace i j (background i j u b) = Polynomial.C (background i j u b) := by
  unfold background
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hj := (Finset.mem_erase.mp hr).1
  have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  have he : displace i j (MvPolynomial.X r) = Polynomial.C (MvPolynomial.X r) := by
    simp [displace, shift, hi, hj]
  simp only [atom, map_mul, displace_scalar, map_pow, he]

theorem background_swap (i j : Fin (n+1)) (u : Word (n+1)) (b : Pattern (n+1)) :
    background i j u (b ∘ Equiv.swap i j) = background i j u b := by
  refine Finset.prod_congr rfl fun r hr => ?_
  have hj := (Finset.mem_erase.mp hr).1
  have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem background_others (e : StaticD01.Pair (n+1)) (u : Word (n+1)) (b : Pattern (n+1)) :
    background e.val.1 e.val.2 (others e u) b = background e.val.1 e.val.2 u b := by
  refine Finset.prod_congr rfl fun r hr => ?_
  have hj := (Finset.mem_erase.mp hr).1
  have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  simp [others, hi, hj]

def motion (i j : Fin (n+1)) (k : ℕ) (x : ℝ) (u : Word (n+1)) (b : Pattern (n+1)) :=
  scalar (x * (c (u i) (b i) * c (u j) (b j)) * signs (top (u i) (b i)) (top (u j) (b j)) k) *
    (center i j ^ (top (u i) (b i) + top (u j) (b j) - k) * background i j u b)

theorem displace_product (h : i ≠ j) (k : ℕ) (x : ℝ) (u : Word (n+1)) (b : Pattern (n+1)) :
    (displace i j (scalar x * productWave u b)).coeff k = motion i j k x u b := by
  have hp : productWave u b = background i j u b * (atom i (u i) (b i) * atom j (u j) (b j)) := by
    unfold productWave
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ j⟩)]
    unfold background outside
    ring
  rw [hp, map_mul, map_mul, displace_scalar, background_displace,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, displace_atom h]
  simp only [motion, map_mul]
  ring

theorem displace_sum (h : i ≠ j) (k : ℕ) (x : ι → ℝ) (u : ι → Word (n+1))
    (b : Pattern (n+1)) :
    (displace i j (superpose u x b)).coeff k = ∑ r, motion i j k (x r) (u r) b := by
  simp only [superpose, map_sum, Polynomial.finset_sum_coeff, displace_product h]

end
end FQHEResearch.StaticD03.Chart