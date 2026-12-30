import FQHEResearch.StaticD03Integer
import Mathlib.Tactic.Ring

/-! A checked integer factorization implies a lower bound for every real
amplitude, independent of the variational constraints. -/

namespace FQHEResearch.StaticD03.TK
noncomputable section

variable {n m : ℕ} {K : Fin n → Fin n → ℤ} {c d : ℤ}
  {w : Fin m → ℤ} {R : Fin m → Fin n → ℤ}

def row (R : Fin m → Fin n → ℤ) (k : Fin m) (x : Fin n → ℝ) :=
  ∑ i, (R k i : ℝ) * x i

theorem certificate.apply (hc : certificate K c d w R) (x : Fin n → ℝ) (i : Fin n) :
    (d : ℝ) * (matrix K x i - c * x i) =
      ∑ k, (w k : ℝ) * R k i * row R k x := by
  have he (j : Fin n) : (d : ℝ) * (K i j - if i = j then (c : ℝ) else 0) =
      ∑ k, (w k : ℝ) * R k i * R k j := by
    have h := congrArg (Int.cast (R := ℝ)) (hc i j)
    simpa only [cast_isum, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_zero] using h
  calc
    _ = ∑ j, ((d : ℝ) * (K i j - if i = j then (c : ℝ) else 0)) * x j := by
      simp only [matrix, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [ite_mul]
    _ = _ := by
      simp only [he, row, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]

theorem certificate.lower (hc : certificate K c d w R) (hd : 0 < d)
    (hw : ∀ k, 0 < w k) (x : Fin n → ℝ) :
    (c : ℝ) * (∑ i, (x i) ^ 2) ≤ quad K x := by
  have he : (d : ℝ) * (quad K x - c * ∑ i, (x i) ^ 2) =
      ∑ k, (w k : ℝ) * (row R k x) ^ 2 := by
    calc
      _ = ∑ i, x i * ((d : ℝ) * (matrix K x i - c * x i)) := by
        rw [quad, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [hc.apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [sq, ← mul_assoc, row, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  have ht : 0 ≤ (d : ℝ) * (quad K x - c * ∑ i, (x i) ^ 2) := by
    rw [he]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (Int.cast_nonneg.mpr (hw i).le) (sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (Int.cast_pos.mpr hd))

theorem quad_form (hn : ∀ x, 0 ≤ quad K x) : Form (quad K) where
  cont := by
    unfold quad matrix
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul
      (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
  scale := by
    intro r x
    unfold quad matrix
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  nonneg := hn

end
end FQHEResearch.StaticD03.TK