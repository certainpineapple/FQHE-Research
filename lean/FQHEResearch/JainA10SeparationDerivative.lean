import FQHEResearch.JainA10SeparationOrbit
import Mathlib.Algebra.Polynomial.Derivative

/-! Identify the actual infinitesimal action on the orbit polynomial
by formal differentiation, including the top single-particle orbital. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F : ℕ}

theorem derivative_rotor (x : ℂ) {n : ℕ} (hn : n ≤ F) :
    derivative (rotor F x n) = C ((F:ℂ)-n) * rotor F x (1+n) := by
  unfold rotor
  rw [derivative_C_mul, derivative_pow, derivative_add, derivative_one,
    derivative_C_mul_X, zero_add, Nat.cast_sub hn, show F-n-1 = F-(1+n) by omega,
    pow_add, pow_one, map_mul]
  ring

private theorem prod_rule {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ[X]) :
    derivative (∏ i ∈ S, f i) =
      ∑ i ∈ S, (∏ j ∈ S.erase i, f j) * derivative (f i) :=
  derivative_prod (s:=S.val) (f:=f)

theorem derivative_orbit_monomial (w : Fin (q+1) → ℂ) (e : Fin (q+1) →₀ ℕ)
    (c : ℂ) (he : ∀ i, e i ≤ F) :
    derivative (orbit F w (MvPolynomial.monomial e c)) =
      orbit F w (lowerLinear F Finset.univ (MvPolynomial.monomial e c)) := by
  change _ = orbit F w (clusterLower F Finset.univ (MvPolynomial.monomial e c))
  rw [orbit_monomial, derivative_C_mul, prod_rule, Finset.mul_sum, clusterLower,
    vectorField, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [derivative_rotor _ (he i), lower_monomial]
  let a := (F:ℂ) - e i
  let b := Finsupp.single i 1 + e
  have hs : a • MvPolynomial.monomial b c = MvPolynomial.C a * MvPolynomial.monomial b c :=
    Algebra.smul_def _ _
  rw [← hs]
  rw [map_smul, orbit_monomial, smul_eq_C_mul, ← Finset.mul_prod_erase _ _ hi]
  have hp : (∏ j ∈ Finset.univ.erase i, rotor F (w j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, rotor F (w j) (e j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [b, Finsupp.single_apply, (Finset.mem_erase.mp hj).1.symm]
  rw [hp, show b i = 1+e i by simp [b]]
  unfold a
  ring

theorem derivative_orbit (w : Fin (q+1) → ℂ) (f : FluxSpace q F) :
    derivative (orbit F w f.val) = orbit F w (lowerFlux Finset.univ f).val := by
  change _ = orbit F w (lowerLinear F Finset.univ f.val)
  rw [MvPolynomial.as_sum f.val, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun e he => derivative_orbit_monomial w e _ fun i =>
    (MvPolynomial.monomial_le_degreeOf i he).trans (f.prop i)

theorem coeff_orbit (w : Fin (q+1) → ℂ) (f : FluxSpace q F) (j : ℕ) :
    (j.factorial : ℂ) * (orbit F w f.val).coeff j =
      MvPolynomial.eval w (descent (lowerFlux Finset.univ) j f).val := by
  induction j generalizing f with
  | zero =>
    have h : (0 : ℂ) ∈ admissible w := fun i => by simp
    rw [coeff_zero_eq_eval_zero, eval_orbit f h]
    simp [weight, Function.comp_def, chart, descent]
  | succ j ih =>
    have hl : ∀ v : FluxSpace q F, descent (lowerFlux Finset.univ) j
        (lowerFlux Finset.univ v) = descent (lowerFlux Finset.univ) (j+1) v := by
      intro v
      clear ih
      induction j with
      | zero => rfl
      | succ k hk => exact congrArg (lowerFlux Finset.univ) hk
    rw [← hl, ← ih, ← derivative_orbit, coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

end
end FQHEResearch.JainA10Separation
