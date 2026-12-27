import FQHEResearch.JainA10ProbeBound
import FQHEResearch.JainA10ProbeRows

namespace FQHEResearch.JainA10Probe
open Polynomial JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalRows JainA05RowSweep JainA05RowProducts

variable {q p : ℕ}

def s₀ (q p : ℕ) := 1 + q*(p+1)

theorem grade_bound {r : Row} {d : ℕ} (h : RowGrade r d) : Bound r d := by
  constructor
  · intro hn
    have he := h.1 _ (show r.1.coeff r.1.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hn)
    omega
  · by_cases hn : r.2 = 0
    · simp [hn]
    exact (h.2 _ (show r.2.coeff r.2.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hn)).le

theorem Q_degree (w : Fin (q+1) → ℂ) : (Q w).natDegree = q+1 := by
  rw [Q,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (w i))]
  simp

theorem remainder_degree (p : ℕ) (w : Fin (q+1) → ℂ) (i : Fin (q+1)) :
    (remainder p w i).natDegree = q*(p+1) := by
  simp only [remainder,factor]
  rw [natDegree_prod_of_monic _ _ (fun j _ => (monic_X_sub_C (w j)).pow (p+1))]
  simp [factor,natDegree_pow,Finset.card_erase_of_mem]

theorem dedicated_degree (p : ℕ) (w : Fin (q+1) → ℂ) (i : Fin (q+1)) :
    (dedicated p (w i) (remainder p w i)).natDegree ≤ s₀ q p := by
  apply le_trans natDegree_mul_le
  rw [remainder_degree,factor,natDegree_pow,natDegree_X_sub_C,mul_one]
  exact Nat.add_le_add_right (by unfold ell; split <;> omega) _

theorem active_bound (p : ℕ) (w : Fin (q+1) → ℂ) {r : Row} {d : ℕ} (h : Bound r d) :
    Bound (active p w r) (d + (q+1)*(p+2)) := by
  have hq : ((Q w)^(p+2)).natDegree = (q+1)*(p+2) := by
    rw [natDegree_pow,Q_degree,mul_comm]
  have he : ((Q w)^(p+2)*r.1).natDegree < d + (q+1)*(p+2) := by
    by_cases hz : r.1 = 0
    · simp [hz]
    apply lt_of_le_of_lt natDegree_mul_le
    rw [hq]
    have := h.1 hz
    omega
  have hd : (derivative (Q w)).natDegree ≤ q := by
    simpa only [Q_degree,Nat.add_sub_cancel] using natDegree_derivative_le (Q w)
  constructor
  · intro _
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt he ?_)
    apply lt_of_le_of_lt natDegree_mul_le
    have hc : (C ((2*p:ℕ):ℂ)*Q w^(p+1)).natDegree ≤ (q+1)*(p+1) := by
      apply le_trans (natDegree_C_mul_le _ _)
      rw [natDegree_pow,Q_degree,mul_comm]
    apply lt_of_le_of_lt (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add hc hd)) h.2)
    rw [show (q+1)*(p+2) = (q+1)*(p+1) + (q+1) by ring]
    omega
  · apply le_trans natDegree_mul_le
    rw [hq,add_comm]
    exact Nat.add_le_add_right h.2 _

end FQHEResearch.JainA10Probe
