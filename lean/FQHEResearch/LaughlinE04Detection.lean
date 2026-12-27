import FQHEResearch.LaughlinE04Cauchy
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n b r d : ℕ}

def ps (n : ℕ) (w : List ℕ) : P n := pw X w
def test (n : ℕ) (c : ℝ) (d : ℕ) (f : List ℕ → ℝ) : P n :=
  moment c d (fun w => f w • ps n w)

def gRow (n r : ℕ) (e : Fin b → ℕ) : P n := ∏ j, g n r (e j)

theorem ps_eval (y : Fin b → ℝ) (w : List ℕ) :
    aeval y (ps b w) = pw y w := by
  unfold ps pw
  have hh := word_map (aeval y).toRingHom (powers (X : Fin b → P b)) w
  simpa [powers, map_sum] using hh

theorem pw_const (y : Fin b → ℝ) (w : List ℕ) :
    pw (fun i => (C (y i) : P n)) w = C (pw y w) := by
  unfold pw
  rw [word_map]
  simp only [powers, map_sum, map_pow]
  rfl

theorem test_eval (y : Fin b → ℝ) (F : P n →ₗ[ℝ] ℝ) (r d : ℕ) :
    aeval y (test b r d (fun w => F (ps n w))) =
    F (PowerSeries.coeff _ d (∏ j, complete (fun i => X i * C (y j)) r)) := by
  have hh := kernel_expansion (X : Fin n → P n) (fun j => C (y j)) (r : ℝ)
    (fun z => complete z r) (fun z => flow_complete z r) d
  rw [hh, map_moment, test]
  change (aeval y).toLinearMap _ = _
  rw [map_moment]
  apply moment_congr
  intro w _
  rw [pw_const, mul_comm, ← smul_eq_C_mul, map_smul]
  change F (ps n w) • aeval y (ps b w) = _
  rw [ps_eval, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

lemma test_zero_of_rows (F : P n →ₗ[ℝ] ℝ)
    (h : ∀ e : Fin b → ℕ, ∑ j, e j = d → F (gRow n r e) = 0) :
    test b r d (fun w => F (ps n w)) = 0 := by
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  change aeval y _ = 0
  rw [test_eval, PowerSeries.coeff_prod, map_sum]
  refine sum_eq_zero fun e he => ?_
  simp only [complete_scale, prod_mul_distrib, ← map_pow, ← map_prod]
  rw [← smul_eq_C_mul, map_smul]
  exact smul_eq_zero_of_right _ (h e (mem_finsuppAntidiag.mp he).1)

lemma test_positive {c : ℝ} (hc : 0 < c) (F : P n →ₗ[ℝ] ℝ)
    (hz : test n c d (fun w => F (ps n w)) = 0) :
    ∀ w, wt w = d → F (ps n w) = 0 := by
  apply moment_sq_zero hc d (fun w => F (ps n w))
  have h := congrArg F hz
  rw [test, map_moment, map_zero] at h
  simpa only [map_smul, smul_eq_mul, sq] using h

theorem annihilate_ps (F : P n →ₗ[ℝ] ℝ) (hr : 0 < r)
    (h : ∀ e : Fin n → ℕ, ∑ j, e j = d → F (gRow n r e) = 0) :
    ∀ w, wt w = d → F (ps n w) = 0 :=
  test_positive (by positivity : (0:ℝ) < r) F (test_zero_of_rows F h)

end FQHEResearch.LaughlinE04
