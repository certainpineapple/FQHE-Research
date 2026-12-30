import FQHEResearch.JainA07Extremal

/-! The terminating highest-weight series. The rising factorial
starts at twice the spin plus two. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02LadderAlgebra JainA02PhysicalHilbert

variable {k M : ℕ}

noncomputable def rising (n r : ℕ) : ℂ :=
  ∏ j ∈ Finset.range r, ((n:ℂ)+2+j)

theorem rising_ne (n r : ℕ) : rising n r ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact_mod_cast (by omega : n+2+j ≠ 0)

noncomputable def factor (n r : ℕ) : ℂ := (-1 : ℂ)^r / rising n r

noncomputable def b (n r : ℕ) : ℂ := factor n r / (r.factorial:ℂ)

@[simp] theorem b_zero (n : ℕ) : b n 0 = 1 := by simp [b,factor,rising]

theorem b_real (n r : ℕ) : conj (b n r) = b n r := by simp [b,factor,rising,map_ofNat]

theorem b_step (n r : ℕ) : b n (r+1) * (((r:ℂ)+1)*((n:ℂ)+2+r)) = -b n r := by
  have hr : rising n (r+1) = rising n r * ((n:ℂ)+2+r) := Finset.prod_range_succ _ _
  have h₁ : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have h₂ : (n:ℂ)+2+r ≠ 0 := by exact_mod_cast (by omega : n+2+r ≠ 0)
  unfold b factor
  rw [pow_succ,hr,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp [rising_ne, Nat.factorial_ne_zero]
  ring

noncomputable def series (n t : ℕ) (f : H k M) :=
  ∑ r ∈ Finset.range (t+1), b n r • block r f

theorem series_weight {n : ℕ} {f : H k M} (hf : zed f = (n:ℂ) • f) (t : ℕ) :
    zed (series n t f) = (n:ℂ) • series n t f := by
  rw [series,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul,block_weight hf,smul_comm]

theorem series_raise {n : ℕ} {f : H k M} (hf : zed f = (n:ℂ) • f) (t : ℕ) :
    up (series n t f) = b n t • descent down t (descent up (t+1) f) := by
  induction t with
  | zero => simp [series,block,descent]
  | succ t ih =>
    rw [series,Finset.sum_range_succ,map_add,map_smul,← show series n t f =
      ∑ r ∈ Finset.range (t+1), b n r • block r f from rfl,ih,
      block_up hf,smul_add,smul_smul,b_step,neg_smul]
    abel

theorem descent_zero (A : H k M →ₗ[ℂ] H k M) (t : ℕ) :
    descent A t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [descent,ih,map_zero]

theorem series_peak {n : ℕ} {f : H k M} (hf : zed f = (n:ℂ) • f) {t : ℕ}
    (hz : descent up (t+1) f = 0) : up (series n t f) = 0 := by
  rw [series_raise hf,hz,descent_zero,smul_zero]

end FQHEResearch.JainA07