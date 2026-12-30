import FQHEResearch.LaughlinE03Rows

/-! Polynomial substitution into a consecutive interval of coefficient rows. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Finset

def combine (n : ℕ) (p : Polynomial R) (q : ℕ → Polynomial R) :=
  ∑ i ∈ range n, C (p.coeff i) * q i

theorem rows_mul {n : ℕ} {p q r : ℕ → Polynomial R}
    (h : ∀ i < n, combine n (p i) q = r i) : rows n p * rows n q = rows n r := by
  ext i j
  change _ = (r i.val).coeff j.val
  rw [← h _ i.isLt, combine, finset_sum_coeff, Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range]
  simp only [rows, Matrix.of_apply, coeff_C_mul]

theorem combine_one {n i : ℕ} (hi : i < n) (q : ℕ → Polynomial R) :
    combine n (X^i) q = q i := by
  simp [combine, coeff_X_pow, apply_ite, ite_mul, hi, eq_comm]

theorem combine_slab {n d e : ℕ} (hle : d+e ≤ n) {p U : Polynomial R}
    (hp : p.natDegree < e) {q : ℕ → Polynomial R} (hq : ∀ i < e, q (d+i) = X^i * U) :
    combine n (X^d * p) q = p * U := by
  unfold combine
  rw [show n = d+(n-d) by omega, sum_range_add]
  have h0 : ∑ i ∈ range d, C ((X^d*p).coeff i) * q i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [coeff_X_pow_mul', if_neg (not_le_of_gt (mem_range.mp hi)), map_zero, zero_mul]
  rw [h0, zero_add]
  have he : p * U = ∑ i ∈ range e, C (p.coeff i) * (X^i * U) := by
    conv_lhs => rw [p.as_sum_range' e hp, sum_mul]
    simp only [← mul_assoc, C_mul_X_pow_eq_monomial]
  rw [he]
  refine Eq.trans (sum_subset (range_mono (by omega : e ≤ n-d)) ?_).symm ?_
  · intro i _ hi
    rw [add_comm d, coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt
      (hp.trans_le (le_of_not_gt (mt mem_range.mpr hi))), map_zero, zero_mul]
  · exact sum_congr rfl fun i hi => by
      rw [hq _ (mem_range.mp hi), add_comm d, coeff_X_pow_mul]

theorem combine_first {n d : ℕ} (hle : d ≤ n) {p U : Polynomial R}
    (hp : p.natDegree < d) {q : ℕ → Polynomial R} (hq : ∀ i < d, q i = X^i * U) :
    combine n p q = p * U := by
  simpa using combine_slab (d := 0) (n := n) (by omega) hp
    (q := q) (U := U) (fun i h => by simpa using hq i h)

theorem deg_shift (k : ℕ) {U : Polynomial R} {d : ℕ} (h : U.natDegree ≤ d) :
    (X^k * U).natDegree ≤ k+d :=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) h)

end FQHEResearch.LaughlinE03