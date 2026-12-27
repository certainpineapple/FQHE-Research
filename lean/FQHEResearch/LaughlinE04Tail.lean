import FQHEResearch.LaughlinE04Delta
import FQHEResearch.LaughlinE04Series

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries

variable {R : Type} [CommRing R] {a m r L : ℕ}

lemma only_one_low (ha : 0 < a) (hm : m + 1 = 2 * r) {e : Expo a}
    (he : e ∈ (delta a ^ m).support) :
    ∃ i, ∀ j : Fin a, j ≠ i → r ≤ e j := by
  by_cases h : ∀ i, r ≤ e i
  · exact ⟨⟨0, ha⟩, fun j _ => h j⟩
  push_neg at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j hj => ?_⟩
  rcases lt_or_gt_of_ne hj with h' | h'
  · have := delta_pair_bound he _ _ h'
    omega
  · have := delta_pair_bound he _ _ h'
    omega

lemma cancel_high (x : R) {k : ℕ} (h : r ≤ k) :
    Capped (forward x ^ k * back x ^ r) (k - r) := by
  have he : forward x ^ k = forward x ^ (k - r) * forward x ^ r := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [he, mul_assoc, ← mul_pow, forward_back, one_pow, mul_one]
  simpa using (capped_forward x).pow (k - r)

/-- In a single monomial all but one of the geometric denominators cancel. -/
lemma cap_monomial (x : Fin a → R) (hx : ∀ i, x i ^ (L + 1) = 0)
    (e : Expo a) (i : Fin a) (hi : ∀ j, j ≠ i → r ≤ e j)
    (k : ℕ) (hk : L + (∑ j, e j) < k + r * (a - 1)) :
    coeff R k ((∏ j, forward (x j) ^ e j) * ∏ j, back (x j) ^ r) = 0 := by
  rw [← prod_mul_distrib, ← prod_erase_mul _ _ (mem_univ i)]
  let s := (univ : Finset (Fin a)).erase i
  have hh (j) (hj : j ∈ s) := hi j (mem_erase.mp hj).1
  have hprod := capped_prod s (fun j => forward (x j) ^ e j * back (x j) ^ r)
    (fun j => e j - r) (fun j hj => cancel_high _ (hh j hj))
  have hlast := ((capped_forward (x i)).pow (e i)).mul (capped_back_pow (hx i) r)
  apply hprod.mul hlast
  have hs : (∑ j ∈ s, (e j - r)) + r * (a - 1) + e i = ∑ j, e j := by
    have hc : (∑ _j ∈ s, r) = r * (a - 1) := by simp [s, mul_comm]
    rw [← hc, ← sum_add_distrib]
    refine Eq.trans (congrArg (· + e i) (sum_congr rfl
      (fun j hj => Nat.sub_add_cancel (hh j hj)))) ?_
    exact sum_erase_add _ _ (mem_univ i)
  dsimp only
  omega

lemma delta_forward (x : Fin a → R) :
    deltaAt (fun i => forward (x i)) =
      (-X) ^ a.choose 2 * C R (deltaAt x) := by
  have h (i j : Fin a) : forward (x j) - forward (x i) =
      -X * C R (x j - x i) := by rw [forward, forward, map_sub]; ring
  simp only [deltaAt, h, prod_mul_distrib, prod_const, ← map_prod, prod_pow_eq_pow_sum,
    pairCount]

def complete (x : Fin a → R) (r : ℕ) := ∏ j, back (x j) ^ r

/-- The rectangular cutoff in the ring with nilpotent orbital variables. -/
theorem cutoff_nil [Algebra ℝ R] (x : Fin a → R) (hx : ∀ i, x i ^ (L + 1) = 0)
    (ha : 0 < a) (hm : m + 1 = 2 * r) {k : ℕ} (hk : L < k + r * (a - 1)) :
    deltaAt x ^ m * coeff R k (complete x r) = 0 := by
  let d := m * a.choose 2
  let f := MvPolynomial.aeval (R := ℝ) (fun j => forward (x j))
  have hf : f (delta a ^ m) = (-X) ^ d * C R (deltaAt x ^ m) := by
    have hf' : f (delta a) = deltaAt (fun j => forward (x j)) := by
      simp [delta, deltaAt, f, map_prod]
    rw [map_pow, hf', delta_forward, mul_pow, ← pow_mul, mul_comm (a.choose 2), ← map_pow]
  have hz : coeff R (k+d) (f (delta a ^ m) * complete x r) = 0 := by
    rw [MvPolynomial.as_sum (delta a ^ m), map_sum, sum_mul, map_sum]
    refine sum_eq_zero fun e he => ?_
    obtain ⟨i, hi⟩ := only_one_low ha hm he
    have hd : (∑ j, e j) = d := by
      have hh := delta_homogeneous a m (MvPolynomial.mem_support_iff.mp he)
      unfold Finsupp.degree at hh
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hh
      simpa [d] using hh
    have hb := cap_monomial x hx e i hi (k + d) (by omega)
    unfold f complete
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), mul_assoc,
      PowerSeries.algebraMap_apply, coeff_C_mul, hb, mul_zero]
  rw [hf, neg_pow, mul_assoc, mul_assoc,
    show (-1 : PowerSeries R)^d = C R ((-1 : R)^d) by simp,
    coeff_C_mul, coeff_X_pow_mul, coeff_C_mul] at hz
  exact (IsUnit.neg isUnit_one |>.pow d).mul_right_eq_zero.mp hz

end FQHEResearch.LaughlinE04
