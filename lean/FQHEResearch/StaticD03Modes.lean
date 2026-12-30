import FQHEResearch.StaticD03JetSigns

/-! Separate the four independent bar coefficients after a pair
collision. The two mixed components occur once in each parity. -/

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {n : ℕ}

def digit (b : Bool) : ℕ := if b then 1 else 0

def swapSides (a : Pair) : Equiv.Perm Side where
  toFun b := (side a.1 b.1, side a.2 b.2)
  invFun b := (side a.1 b.1, side a.2 b.2)
  left_inv := by rintro ⟨b,d⟩; simp [side]
  right_inv := by rintro ⟨b,d⟩; simp [side]

def part (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) (q : Side) :=
  scalar (x * (c u.1 q.1 * c u.2 q.2) * signs (top u.1 q.1) (top u.2 q.2) k) *
    (z ^ (top u.1 q.1 + top u.2 q.2 - k) * y)

def readout (x : ℝ) (u : Pair) (z y : P n) (k h d : ℕ) :=
  ∑ q : Side, scalar (x * scale u q 0 * planeJet (monomial u q) k h) *
    (if (exponent (monomial u q) k h 0 0).bar = d then
      z ^ (exponent (monomial u q) k h 0 0).z * y else 0)

theorem readout_sum (x : ℝ) (u : Pair) (z y : P n) (k h d : ℕ) :
    readout x u z y k h d = ∑ q : Side,
      if digit q.1 + digit q.2 - h = d then
        scalar (signs (digit q.1) (digit q.2) h) * part x u z y k q else 0 := by
  symm
  refine Fintype.sum_equiv (swapSides u) _ _ fun q => ?_
  rw [show swapSides u q = (side u.1 q.1, side u.2 q.2) from rfl]
  simp only [part, digit, scale, c, top, planeJet, exponent, monomial,
    side_bar, Nat.sub_zero, add_zero, map_mul]
  split_ifs <;> ring

theorem readout_00 (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) :
    readout x u z y k 0 0 = part x u z y k (false,false) := by
  simp [readout_sum, Fintype.sum_prod_type, digit, signs_zero]

theorem readout_11 (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) :
    readout x u z y k 0 2 = part x u z y k (true,true) := by
  simp [readout_sum, Fintype.sum_prod_type, digit, signs_zero]

theorem readout_add (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) :
    readout x u z y k 0 1 = part x u z y k (false,true) + part x u z y k (true,false) := by
  simp [readout_sum, Fintype.sum_prod_type, digit, signs_zero, add_comm]

theorem readout_sub (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) :
    readout x u z y k 1 0 = part x u z y k (false,true) - part x u z y k (true,false) := by
  have h₁ : signs 0 0 1 = 0 := by norm_num [signs, Finset.sum_range_succ]
  have h₂ : signs 0 1 1 = 1 := by norm_num [signs, Finset.sum_range_succ]
  have h₃ : signs 1 0 1 = -1 := by norm_num [signs, Finset.sum_range_succ]
  simp [readout_sum, Fintype.sum_prod_type, digit, h₁, h₂, h₃, sub_eq_add_neg, add_comm]

theorem scalar_smul (x : ℝ) (P' : P n) : x • P' = scalar x * P' := by
  rw [← IsScalarTower.algebraMap_smul ℂ x P', MvPolynomial.smul_eq_C_mul]
  rfl

end
end FQHEResearch.StaticD03.Chart

/-! Translate labelled collision amplitudes back to the polynomial
vanishing conditions, including the two different mixed parities. -/

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {n p l : ℕ} {ι : Type} [Fintype ι] {i j : Fin (n+1)}

theorem readout_zero (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i < j)
    (hz : ∀ v, row p u x ⟨(i,j),hij⟩ v = 0)
    {k h : ℕ} (hk : k+h < p) (b : Pattern (n+1)) (d : ℕ) :
    ∑ r, readout (x r) (u r i, u r j) (center i j) (background i j (u r) b) k h d = 0 := by
  let e : StaticD01.Pair (n+1) := ⟨(i,j),hij⟩
  have hbg (r : ι) : background i j (others e (u r)) b = background i j (u r) b :=
    background_others e (u r) b
  have ht := test_all u x e hz hk (fun v q =>
    if q.bar = d then center i j ^ q.z * background i j v b else 0)
  rw [Fintype.sum_prod_type] at ht
  simp only [hbg, scalar_smul] at ht
  exact ht

def sample (u : ι → Word (n+1)) (x : ι → ℝ) (i j : Fin (n+1))
    (b : Pattern (n+1)) (k : ℕ) (q : Side) :=
  ∑ r, part (x r) (u r i, u r j) (center i j) (background i j (u r) b) k q

theorem sample_coeff (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i ≠ j)
    (b : Pattern (n+1)) (k : ℕ) :
    (displace i j (superpose u x b)).coeff k = sample u x i j b k (b i,b j) :=
  displace_sum hij k x u b

theorem sample_swap (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i ≠ j)
    (b : Pattern (n+1)) (k : ℕ) :
    (displace i j (superpose u x (b ∘ Equiv.swap i j))).coeff k =
      sample u x i j b k (b j,b i) := by
  rw [sample_coeff u x hij]
  simp only [sample, background_swap, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]

theorem pair_of_row (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i < j)
    (hz : ∀ v, row (l+1) u x ⟨(i,j),hij⟩ v = 0) :
    PairZero l (superpose u x) i j := by
  intro b
  split_ifs with hb
  · intro k hk
    rw [sample_coeff u x hij.ne, hb]
    have H := readout_zero u x hij hz (k := k) (h := 0) hk b
    cases b j
    · simpa only [readout_00, sample] using H 0
    · simpa only [readout_11, sample] using H 2
  · constructor
    · intro k hk
      rw [map_add, Polynomial.coeff_add, sample_coeff u x hij.ne, sample_swap u x hij.ne]
      have H := readout_zero u x hij hz (k := k) (h := 0) hk b 1
      simp only [readout_add, Finset.sum_add_distrib] at H
      unfold sample
      cases hi : b i <;> cases hj : b j <;>
        first | exact H | exact (add_comm _ _).trans H | exact (hb (hi.trans hj.symm)).elim
    · intro k hk
      rw [map_sub, Polynomial.coeff_sub, sample_coeff u x hij.ne, sample_swap u x hij.ne]
      have H := readout_zero u x hij hz (k := k) (h := 1) (by omega) b 0
      simp only [readout_sub, Finset.sum_sub_distrib] at H
      unfold sample
      cases hi : b i <;> cases hj : b j <;>
        first | exact H | exact sub_eq_zero.mpr (sub_eq_zero.mp H).symm |
          exact (hb (hi.trans hj.symm)).elim

end
end FQHEResearch.StaticD03.Chart