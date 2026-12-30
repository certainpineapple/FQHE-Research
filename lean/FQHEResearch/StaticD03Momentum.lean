import FQHEResearch.StaticD03Magnetic

/-! The local angular selection rule follows from the actual monomial
exponents. A truncated power can only occur with zero coefficient. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart
noncomputable section

theorem single_charge {x : Orb} {b : Bool} {t : ℝ} (h : coeff x b t ≠ 0) :
    charge (powers x b) = (deficit x : ℤ) - 1 := by
  obtain ⟨a,r⟩ := x
  cases a <;> cases b <;> simp [charge, powers, deficit, level, coeff] at h ⊢
  omega

theorem jet_charge {x : Chart.Pair} {b : Side} {k h r s : ℕ} {t : ℝ}
    (hr : r ≤ k) (hs : s ≤ h) (hb : scale x b t ≠ 0)
    (hj : jet (monomial x b) k h r s t ≠ 0) :
    charge (exponent (monomial x b) k h r s) = (momentum x : ℤ) - 2 - k + h := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hb
  have ha := single_charge h₁
  have hc := single_charge h₂
  have hz : k-r ≤ (powers x.1 b.1).z + (powers x.2 b.2).z := by
    by_contra! H
    exact hj (by simp [jet, monomial, signs_above H])
  have hd : h-s ≤ (powers x.1 b.1).bar + (powers x.2 b.2).bar := by
    by_contra! H
    exact hj (by simp [jet, monomial, signs_above H])
  simp only [charge, exponent, monomial, momentum] at *
  omega

theorem angular_zero {x y : Chart.Pair} (hm : momentum x ≠ momentum y)
    {a b : Side} {t : ℝ} (ha : scale x a t ≠ 0) (hb : scale y b t ≠ 0) (k h : ℕ) :
    Chart.overlap (monomial x a) (monomial y b) k h t = 0 := by
  refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs =>
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  by_cases h₁ : jet (monomial x a) k h r s t = 0
  · rw [h₁,zero_mul,zero_mul]
  by_cases h₂ : jet (monomial y b) k h i j t = 0
  · rw [h₂,mul_zero,zero_mul]
  have h₃ := jet_charge (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) ha h₁
  have h₄ := jet_charge (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hb h₂
  unfold charge at h₃ h₄
  rw [moment, if_neg (by omega), mul_zero]

theorem local_zero {x y : Chart.Pair} (hm : momentum x ≠ momentum y) (p : ℕ) (t : ℝ) :
    contact p x y t = 0 := by
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : scale x a t = 0
  · rw [ha,zero_mul,zero_mul]
  by_cases hb : scale y b t = 0
  · rw [hb,mul_zero,zero_mul]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => angular_zero hm ha hb _ _)

end
end FQHEResearch.StaticD03.Sphere