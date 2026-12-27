import FQHEResearch.JainA02TargetClusterOrder

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02HighestWeightDegree

variable {m : ℕ} {a b : Fin (m+1)} {S : Finset (Fin (m+1))} {c : ℕ} {Q : P m}

theorem remove_edge (ha : a ∈ S) (hb : b ∉ S) (r : ℕ)
    (h : orderAtLeast S c ((X b-X a)^r * Q)) : orderAtLeast S c Q := by
  letI : NoZeroDivisors (P m) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  apply order_cancel_factor S c 0 _ _ _ rfl h (offsetScale S ((X b-X a)^r)) (by simp)
  rw [Polynomial.coeff_zero_eq_eval_zero, map_pow, Polynomial.eval_pow]
  apply pow_ne_zero
  simp [offsetScale, ha, hb, X_ne_zero]

theorem remove_edge' (ha : a ∉ S) (hb : b ∈ S) (r : ℕ)
    (h : orderAtLeast S c ((X b-X a)^r * Q)) : orderAtLeast S c Q := by
  letI : NoZeroDivisors (P m) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  apply order_cancel_factor S c 0 _ _ _ rfl h (offsetScale S ((X b-X a)^r)) (by simp)
  rw [Polynomial.coeff_zero_eq_eval_zero, map_pow, Polynomial.eval_pow]
  apply pow_ne_zero
  simp [offsetScale, ha, hb, X_ne_zero]

private theorem tight_zero (d : Fin (m+1) →₀ ℕ) (h : orderAtLeast S c Q)
    (hd : subsetDegree S d = c) (ha : a ∈ S) (b : Fin (m+1)) (q : ℕ) :
    coeff d (X a * ((X b-X a)^q * Q)) = 0 := by
  have hq := order_mul S 0 c _ _ (order_any S ((X b-X a)^q)) h
  have hh := order_mul S 1 _ _ _ (order_X S a ha) hq
  by_contra hn
  have hk := hh d hn
  omega

theorem edge_first (d : Fin (m+1) →₀ ℕ) (h : orderAtLeast S c Q)
    (hd : subsetDegree S d = c) (ha : a ∈ S) (hb : b ∉ S) (r : ℕ) :
    coeff (Finsupp.single b r + d) ((X b-X a)^r * Q) = coeff d Q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : Finsupp.single b (r+1) = Finsupp.single b 1 + Finsupp.single b r := by
      rw [← Finsupp.single_add, Nat.add_comm r 1]
    have he : subsetDegree S (Finsupp.single b (r+1) + d) = c := by
      rw [degree_add, hd, show subsetDegree S (Finsupp.single b (r+1)) = 0 by
        apply Finset.sum_eq_zero
        intro i hi
        have hn : b ≠ i := fun h => hb (h.symm ▸ hi)
        simp [Finsupp.single_apply, hn], zero_add]
    rw [pow_succ', mul_assoc, sub_mul, coeff_sub, tight_zero _ h he ha b r,
      hs, add_assoc, coeff_X_mul, sub_zero]
    exact ih

/-- At a tight three-electron prefix the next coefficient is
minus the exponent of the internal difference times the first. -/
theorem edge_second {T : Finset (Fin (m+1))} (d : Fin (m+1) →₀ ℕ)
    (h : orderAtLeast S c Q) (h' : orderAtLeast T c Q)
    (hd : subsetDegree S d = c) (hd' : subsetDegree T d = c)
    (ha : a ∈ S) (hb : b ∉ S) (ha' : a ∉ T) (hb' : b ∈ T) (r : ℕ) :
    coeff (Finsupp.single a 1 + (Finsupp.single b r + d)) ((X b-X a)^(r+1)*Q) =
      -((r:ℂ)+1)*coeff d Q := by
  induction r with
  | zero =>
    have he : subsetDegree T (Finsupp.single a 1 + d) = c := by
      rw [degree_add, degree_single, if_neg ha', zero_add, hd']
    have hz := tight_zero _ h' he hb' a 0
    rw [pow_zero, one_mul] at hz
    simp [sub_mul, coeff_sub, hz]
  | succ r ih =>
    have hs : Finsupp.single b (r+1) = Finsupp.single b 1 + Finsupp.single b r := by
      rw [← Finsupp.single_add, Nat.add_comm r 1]
    rw [pow_succ', mul_assoc, sub_mul, coeff_sub, coeff_X_mul,
      edge_first d h hd ha hb, hs, add_assoc, add_left_comm, coeff_X_mul, ih]
    push_cast
    ring

end FQHEResearch.PairedH01
