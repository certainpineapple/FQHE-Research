import FQHEResearch.LaughlinE03Generator
import FQHEResearch.LaughlinE03Toeplitz

/-! The residue matrix has exactly the determinant used for recovery. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

def liftZ (s m : ℕ) : Polynomial (PowerSeries (Q s m)) :=
  (Zq s m).map (PowerSeries.C _)

theorem full_lift (s m : ℕ) : Full s (liftZ s m) := (full_Zq s m).map _

theorem sheet_eq (s a m : ℕ) :
    table s a (liftZ s m) (gen (Q s m) s a) = grid s a m := by
  ext i j : 1
  cases i with
  | inl r =>
    let k := (finSumFinEquiv j).val
    change (opRow (gen (Q s m) s a) r.val).coeff k = powerRow s a r k
    rw [opRow_coeff, gen_coeff, powerRow]
    split_ifs <;> first | rfl | exact mul_zero _ | omega
  | inr i =>
    let k := (finSumFinEquiv j).val
    change (X^i.val * liftZ s m).coeff k = lowerRow s m i.val k
    rw [coeff_X_pow_mul', lowerRow]
    by_cases hi : i.val ≤ k
    · rw [if_pos hi]
      by_cases h : k-i.val ≤ s
      · rw [if_pos (And.intro hi h), liftZ, coeff_map, Zq, coeff_map]
        rfl
      · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt
          ((full_lift s m).deg.trans_lt (by omega : s < k-i.val))]
    · rw [if_neg hi, if_neg (by omega)]

theorem grid_mixed (s a m : ℕ) [Nontrivial (Q s m)] :
    (grid s a m).det = (mixedMat s (liftZ s m) (gen (Q s m) s a)).det := by
  rw [← sheet_eq, table_det (full_lift _ _) (gen_deg _ _)]

end FQHEResearch.LaughlinE03