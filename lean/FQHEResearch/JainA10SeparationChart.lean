import FQHEResearch.JainA10SeparationJets
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FieldSimp

/-! The one-dimensional polynomial action and its affine chart.
We only divide at points of definition. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {q d : ℕ} {t : ℂ} {w : Fin (q+1) → ℂ}

def chart (t : ℂ) (x : ℂ) := x / (1+t*x)

def admissible (w : Fin (q+1) → ℂ) : Set ℂ := {t | ∀ i, 1+t*w i ≠ 0}

theorem infinite_admissible (w : Fin (q+1) → ℂ) : (admissible w).Infinite := by
  letI : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  refine (Set.infinite_univ.diff (Set.finite_range (fun i => pole (w i)))).mono ?_
  intro t ht i hi
  have hw : w i ≠ 0 := by intro hz; simp [hz] at hi
  apply ht.2
  refine ⟨i, ?_⟩
  apply mul_right_cancel₀ hw
  change pole (w i) * w i = t * w i
  rw [pole, neg_mul, inv_mul_cancel₀ hw]
  exact (eq_neg_of_add_eq_zero_right hi).symm

theorem infinite_affine (t : ℂ) : Set.Infinite {x : ℂ | 1+t*x ≠ 0} := by
  apply (infinite_admissible (q:=0) (fun _ => t)).mono
  exact fun x hx => by simpa [mul_comm] using hx 0

theorem chart_injective (ht : t ∈ admissible w) (hw : Function.Injective w) :
    Function.Injective (chart t ∘ w) := by
  intro i j hij
  apply hw
  have h := (div_eq_div_iff (ht i) (ht j)).mp hij
  rw [mul_add, mul_add, mul_one, mul_one, mul_left_comm (w i), mul_left_comm (w j),
    mul_comm (w i) (w j)] at h
  exact add_right_cancel h

theorem chart_diff {x y : ℂ} (hx : 1+t*x ≠ 0) (hy : 1+t*y ≠ 0) :
    chart t x - chart t y = (x-y) / ((1+t*x)*(1+t*y)) := by
  unfold chart
  field_simp
  ring

def weight (F : ℕ) (t : ℂ) (w : Fin (q+1) → ℂ) := ∏ i, (1+t*w i)^F

def turn (d : ℕ) (t : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  columns fun j => X^j*(1+C t*X)^(d-j)

theorem eval_turn {x : ℂ} (hx : 1+t*x ≠ 0) {g : ℂ[X]} (hg : g.natDegree ≤ d) :
    (turn d t g).eval x = (1+t*x)^d * g.eval (chart t x) := by
  let f (z : ℂ) := (aeval z : ℂ[X] →ₐ[ℂ] ℂ).toLinearMap
  refine by_monomials ((f x).comp (turn d t)) ((1+t*x)^d • f (chart t x)) ?_ g hg
  intro j hj
  change (turn d t (X^j)).eval x = (1+t*x)^d * (X^j : ℂ[X]).eval (chart t x)
  rw [turn, columns_X]
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, chart, div_pow]
  conv => rhs; lhs; rw [← Nat.sub_add_cancel hj, pow_add]
  field_simp
  ring

theorem turn_power (d : ℕ) (t s : ℂ) :
    turn d t ((1+C s*X)^d) = (1+C (t+s)*X)^d := by
  have hb : (1+C s*X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  apply eq_of_infinite_eval_eq
  refine (infinite_affine t).mono ?_
  intro x hx
  change 1+t*x ≠ 0 at hx
  simp only [Set.mem_setOf_eq, eval_turn hx (by
    rw [natDegree_pow]; simpa using Nat.mul_le_mul_left d hb :
      ((1+C s*X)^d).natDegree ≤ d), eval_pow, eval_add, eval_mul, eval_C, eval_one, eval_X]
  rw [← mul_pow]
  congr 1
  unfold chart
  field_simp
  ring

end
end FQHEResearch.JainA10Separation
