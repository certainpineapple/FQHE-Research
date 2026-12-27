import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

def wt : List ℕ → ℕ
  | [] => 0
  | k :: w => k + 1 + wt w

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Expand a homogeneous Cauchy kernel by ordered compositions of d.
Each step is the coefficient recursion from logarithmic differentiation. -/
def moment (c : ℝ) (d : ℕ) (f : List ℕ → V) : V :=
  match d with
  | 0 => f []
  | n + 1 => (c / ((n : ℝ) + 1)) •
      ∑ k : Fin (n+1), moment c (n-k.val) (fun w => f (k.val :: w))
termination_by d
decreasing_by omega

theorem map_moment (T : V →ₗ[ℝ] W) (c : ℝ) (d : ℕ) (f : List ℕ → V) :
    T (moment c d f) = moment c d (fun w => T (f w)) := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    cases d with
    | zero => rw [moment, moment]
    | succ n =>
      rw [moment, moment, map_smul, map_sum]
      congr 1
      exact sum_congr rfl fun k _ => ih _ (by omega) _

theorem moment_congr (c : ℝ) (d : ℕ) {f g : List ℕ → V}
    (h : ∀ w, wt w = d → f w = g w) : moment c d f = moment c d g := by
  induction d using Nat.strong_induction_on generalizing f g with
  | h d ih =>
    cases d with
    | zero => rw [moment, moment]; exact h [] rfl
    | succ n =>
      rw [moment, moment]
      congr 1
      refine sum_congr rfl fun k _ => ih _ (by omega) ?_
      intro w hw
      apply h
      rw [wt, hw]
      omega

theorem moment_zero (c : ℝ) (d : ℕ) {f : List ℕ → V} (h : ∀ w, wt w = d → f w = 0) :
    moment c d f = 0 := by
  have hz := map_moment (0 : V →ₗ[ℝ] V) c d f
  simp only [LinearMap.zero_apply] at hz
  exact (moment_congr c d h).trans hz.symm

theorem moment_nonneg {c : ℝ} (hc : 0 < c) (d : ℕ) (f : List ℕ → ℝ)
    (hf : ∀ w, 0 ≤ f w) : 0 ≤ moment c d f := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    cases d with
    | zero => rw [moment]; apply hf
    | succ n =>
      rw [moment, smul_eq_mul]
      exact mul_nonneg (div_nonneg hc.le (by positivity))
        (sum_nonneg fun k _ => ih _ (by omega) _ fun _ => hf _)

theorem moment_sq_zero {c : ℝ} (hc : 0 < c) (d : ℕ) (f : List ℕ → ℝ)
    (hz : moment c d (fun w => (f w)^2) = 0) (w) (hw : wt w = d) : f w = 0 := by
  subst d
  induction w generalizing f with
  | nil =>
    rw [wt, moment] at hz
    exact sq_eq_zero_iff.mp hz
  | cons k w ih =>
    rw [wt, show k + 1 + wt w = (k + wt w) + 1 by omega, moment, smul_eq_mul] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun i _ => moment_nonneg hc _ _ (fun _ => sq_nonneg _))).mp h
      ⟨k, by omega⟩ (mem_univ _)
    simp only [Nat.add_sub_cancel_left] at hh
    exact ih (fun l => f (k :: l)) hh

end FQHEResearch.LaughlinE04
