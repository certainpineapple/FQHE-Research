import FQHEResearch.JainA02GlobalRaise
import Mathlib.Algebra.Polynomial.Derivative

/-! Common translations from the infinitesimal raising operator.
This works on a stable subspace without a singlet assumption. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02GlobalRaise

variable {N : ℕ}

noncomputable def push (c : ℂ) : P N →ₐ[ℂ] P N := aeval (fun i => X i + C c)

noncomputable def family : P N →+* Polynomial (P N) :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (X i) + Polynomial.X)

theorem push_eval (c : ℂ) (F : P N) :
    Polynomial.eval (C c) (family F) = push c F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [family,push]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.eval_mul,hf,map_mul]
    simp [family,push]

theorem family_deriv (F : P N) :
    Polynomial.derivative (family F) = family (globalRaise F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [family,globalRaise_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,globalRaise_add,map_add]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.derivative_mul,hf,globalRaise_mul,globalRaise_X]
    simp [family]

theorem push_mem (U : Submodule ℂ (P N)) (hr : ∀ f ∈ U, globalRaise f ∈ U)
    (c : ℂ) {F : P N} (hf : F ∈ U) : push c F ∈ U := by
  have hh (i : ℕ) (f : P N) (h : f ∈ U) : (family f).coeff i ∈ U := by
    induction i generalizing f with
    | zero =>
      have he : push 0 f = f := by
        clear h
        induction f using MvPolynomial.induction_on with
        | C a => simp [push]
        | add f g hf hg => simp [hf,hg]
        | mul_X f j hf => rw [map_mul,hf]; simp [push]
      rwa [Polynomial.coeff_zero_eq_eval_zero,← map_zero (C : ℂ →+* P N),push_eval,he]
    | succ i ih =>
      have ht := ih _ (hr _ h)
      rw [← family_deriv,Polynomial.coeff_derivative] at ht
      have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
      apply (Submodule.smul_mem_iff U hn).mp
      rw [Algebra.smul_def,algebraMap_eq,map_add,map_natCast,map_one,mul_comm]
      exact ht
  rw [← push_eval,Polynomial.eval_eq_sum_range]
  apply U.sum_mem
  intro i _
  rw [mul_comm,← map_pow,← algebraMap_eq,← Algebra.smul_def]
  exact U.smul_mem _ (hh i _ hf)

end FQHEResearch.SingleHole
