import FQHEResearch.StaticD03Cross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The normalized falling factorials appearing in contact Taylor
coefficients and in all fixed-degree radial integrals. -/

namespace FQHEResearch.StaticD03
open Filter Topology
noncomputable section

def falling (b c r k : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, ((b:ℝ) + ((c:ℝ)-r-i)*t)

theorem falling_zero (b c r k : ℕ) : falling b c r k 0 = b ^ k := by simp [falling]

theorem falling_cont (b c r k : ℕ) : Continuous (falling b c r k) :=
  continuous_finset_prod _ fun _ _ => continuous_const.add (continuous_const.mul continuous_id)

theorem falling_flux {N b c r k : ℕ} (hn : 0 < N) (hk : r + k ≤ b*N + c) :
    falling b c r k (1/N) = ((b*N+c-r).descFactorial k : ℝ) / N^k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have ht := ih (by omega)
    unfold falling at ht ⊢
    rw [Finset.prod_range_succ, ht, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ b*N+c-r), Nat.cast_sub (by omega : r ≤ b*N+c),
      Nat.cast_add, Nat.cast_mul, pow_succ]
    field_simp
    ring

def radial (b c a : ℕ) (t : ℝ) : ℝ :=
  (Nat.factorial a : ℝ) / falling b c 0 (a+1) t

theorem radial_zero (b c a : ℕ) :
    radial b c a 0 = (Nat.factorial a : ℝ) / (b:ℝ)^(a+1) := by rw [radial, falling_zero]

theorem radial_regular {b : ℕ} (hb : 0 < b) (c a : ℕ) : ContinuousAt (radial b c a) 0 := by
  apply ContinuousAt.div continuousAt_const (falling_cont b c 0 (a+1)).continuousAt
  rw [falling_zero]
  positivity

theorem radial_limit {b : ℕ} (hb : 0 < b) (c a : ℕ) :
    Tendsto (fun n : ℕ => radial b c a (1/n)) atTop
      (𝓝 ((Nat.factorial a : ℝ) / (b:ℝ)^(a+1))) := by
  rw [← radial_zero b c a]
  exact (radial_regular hb c a).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat

theorem radial_flux {N b c a : ℕ} (hn : 0 < N) (hk : a+1 ≤ b*N+c) :
    radial b c a (1/N) = (N:ℝ)^(a+1) * Nat.factorial a *
      Nat.factorial (b*N+c-(a+1)) / Nat.factorial (b*N+c) := by
  have he : (Nat.factorial (b*N+c-(a+1)) : ℝ) *
      (b*N+c).descFactorial (a+1) = Nat.factorial (b*N+c) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hq : (Nat.factorial (b*N+c-(a+1)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [radial, falling_flux hn (by omega), Nat.sub_zero, ← he,
    div_div_eq_mul_div, mul_comm (Nat.factorial a : ℝ), mul_comm (Nat.factorial _ : ℝ)
      ((b*N+c).descFactorial (a+1) : ℝ), mul_div_mul_right _ _ hq]

end
end FQHEResearch.StaticD03