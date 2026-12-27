import FQHEResearch.JainA05RowSweep
import FQHEResearch.JainA02OriginalSinglet
import FQHEResearch.JainA02ClusterLie

/-! Paper I, §§9–11. The Euler degree of a local determinant
shifts by w−1 for each row of weight w, including w=0. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant JainA02RelativeIdeal
open JainA02OriginalSinglet JainA02ClusterLie JainA02PhysicalSU2

variable {q : ℕ}

def RowGrade (R : Row) (w : ℕ) : Prop :=
  (∀ k, R.1.coeff k ≠ 0 → k+1=w) ∧ (∀ k, R.2.coeff k ≠ 0 → k=w)

private theorem lift_Euler (i : Fin (q+1)) (R : Polynomial ℂ) (b w : ℕ)
    (hR : ∀ k, R.coeff k ≠ 0 → k+b=w) :
    globalEuler (chargedLiftRow i R) = C ((w : ℂ)-b) * chargedLiftRow i R := by
  by_cases h : ∀ k, R.coeff k = 0
  · have hz : R = 0 := by ext k; simp [h]
    simp [hz, chargedLiftRow, globalEuler, vector_zero]
  obtain ⟨k,hk⟩ := not_forall.mp h
  have hw := hR k hk
  have he : R = Polynomial.C (R.coeff k) * Polynomial.X^k := by
    ext j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hj
    · rw [hj,mul_one]
    · rw [mul_zero]
      by_contra hn
      have h' := hR j hn
      omega
  have hx : globalEuler (X i : P q) = C 1 * X i := by
    rw [globalEuler, vector_X _ _ _ (Finset.mem_univ _), pow_one, map_one, one_mul]
  have hy := Euler_pow _ _ hx k
  rw [he, chargedLiftRow_mul, chargedLiftRow_C,
    show chargedLiftRow i (Polynomial.X^k) = (X i : P q)^k by simp [chargedLiftRow],
    globalEuler, vector_C_mul]
  rw [globalEuler] at hy
  rw [hy, ← hw, Nat.cast_add, add_sub_cancel_right, mul_one]
  ring

private theorem partial_Euler (i : Fin (q+1)) (H : P q) (d : ℂ)
    (hH : globalEuler H = C d * H) :
    globalEuler (chargedPartial i H) = C (d-1) * chargedPartial i H := by
  have he := partial_vector Finset.univ 1 i (Finset.mem_univ _) H
  unfold globalEuler at *
  rw [hH, chargedPartial_mul, chargedPartial_C] at he
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, zero_mul, zero_add] at he
  rw [map_sub, map_one, sub_mul, one_mul, he]
  abel

theorem localRow_Euler (R : Row) (w : ℕ) (hr : RowGrade R w)
    (i : Fin (q+1)) (H : P q) (d : ℂ) (hH : globalEuler H = C d * H) :
    globalEuler (localRow R i H) = C ((w : ℂ)-1+d) * localRow R i H := by
  have ha := Euler_mul _ _ _ _ (lift_Euler i R.1 1 w hr.1) hH
  have hb := Euler_mul _ _ _ _ (lift_Euler i R.2 0 w hr.2) (partial_Euler i H d hH)
  unfold globalEuler at *
  rw [localRow_apply, chargedRowAt, vector_add, ha, hb, Nat.cast_one, Nat.cast_zero,
    sub_zero, show (w : ℂ)+(d-1) = (w : ℂ)-1+d by ring, mul_add]

theorem sweep_Euler (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, RowGrade (r i) (w i)) (l : List (Fin (q+1))) (hl : l.Nodup)
    (H : P q) (d : ℂ) (hH : globalEuler H = C d * H) :
    globalEuler (sweep (fun i => localRow (r i) i) l H) =
      C ((∑ i ∈ l.toFinset, ((w i : ℂ)-1)) + d) * sweep (fun i => localRow (r i) i) l H := by
  induction l with
  | nil => simpa [sweep] using hH
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [sweep, List.toFinset_cons, Finset.sum_insert (by simpa using hi), add_assoc]
    exact localRow_Euler _ _ (hr i) _ _ _ (ih hn)

end FQHEResearch.JainA05RankStability.Exterior
