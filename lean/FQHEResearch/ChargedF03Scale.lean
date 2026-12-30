import FQHEResearch.ChargedF03Counts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The fixed-rank leading term of a binomial with affine top entry. -/

open Filter Topology
namespace FQHEResearch.ManyHoles

noncomputable def scaled (h s c : ℕ) : ℝ := (h.factorial : ℝ) * c / (s : ℝ)^h

theorem affine (a b k : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun s : ℕ => ((a*s+b-k : ℕ) : ℝ) / s) atTop (𝓝 (a : ℝ)) := by
  have ht : Tendsto (fun s : ℕ => ((b:ℝ)-k) / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (a:ℝ))).add ht
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (k+1)] with s hs
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hk : k ≤ a*s+b := by
    have := Nat.mul_le_mul_right s ha
    omega
  rw [Nat.cast_sub hk,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem scaled_choose (a b h : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun s : ℕ => scaled h s ((a*s+b).choose h)) atTop (𝓝 ((a:ℝ)^h)) := by
  simp only [scaled,← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  induction h with
  | zero => simp [Nat.descFactorial]
  | succ k ih =>
    simp only [Nat.descFactorial_succ,Nat.cast_mul,pow_succ',mul_div_mul_comm]
    exact (affine a b k ha).mul ih

theorem scaled_symCount (r : ℕ) :
    Tendsto (fun s : ℕ => scaled r s (symCount s r)) atTop (𝓝 1) := by
  cases r with
  | zero => simp [scaled,symCount]
  | succ r => simpa [symCount,Nat.add_assoc] using scaled_choose 1 r (r+1) le_rfl

end FQHEResearch.ManyHoles
