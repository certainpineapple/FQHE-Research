import FQHEResearch.StaticD03FrameTaylor
import FQHEResearch.StaticD03JetSigns

/-! The two literal Taylor polynomials at real chart radius w, with
the scalar spinor denominator removed. The variables for holomorphic
and antiholomorphic displacement are extracted independently. -/

namespace FQHEResearch.StaticD03.Chart
open Polynomial
noncomputable section

theorem shift_coeff (w : ℝ) (a b k : ℕ) :
    ((C w-X)^a * (C w+X)^b).coeff k = signs a b k * w^(a+b-k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, signs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := shifted_power w (-1) a j
  have h₂ := shifted_power w 1 b (k-j)
  simp only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg, one_pow, mul_one] at h₁ h₂
  rw [h₁,h₂]
  by_cases ha : j ≤ a
  · by_cases hb : k-j ≤ b
    · have := Finset.mem_range.mp hj
      rw [show a+b-k = a-j+(b-(k-j)) by omega, pow_add]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show b < k-j by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show a < j by omega)]

def displaced (N m a c : ℕ) (w : ℝ) : Polynomial ℝ :=
  ((1 + C (w/N)*X)^(m-a) * (1 - C (w/N)*X)^(m-c)) * ((C w-X)^a * (C w+X)^c)

def spinorJet (N k h : ℕ) (u : Product) (w : ℝ) :=
  (displaced N (N+1) u.left.z u.right.z w).coeff k *
    (displaced N 1 u.left.bar u.right.bar w).coeff h

theorem spinor_expansion {N : ℕ} (hn : 0 < N) (k h : ℕ) (u : Product)
    (hu : max u.left.z u.right.z ≤ N+1) (w : ℝ) :
    spinorJet N k h u w =
    ∑ i : Sphere.Split k h, Sphere.pieceJet N k h u i *
      w^((Sphere.profileJet k h u i).z + (Sphere.profileJet k h u i).bar) := by
  unfold spinorJet displaced
  conv_lhs =>
    lhs
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_lhs =>
    rhs
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [common_chart hn hu,shift_coeff,shift_coeff,
    mul_comm ((1 + C (w/N)*X)^(1-u.left.bar)), signs_coeff]
  simp only [Sphere.pieceJet, Sphere.profileJet, jet, exponent, pow_add, div_pow, one_pow]
  ring

end
end FQHEResearch.StaticD03.Chart