import FQHEResearch.JainA10SeparationDerivative
import FQHEResearch.JainA10SeparationCovariance

/-! Paper I, (A.8). Construct L on monomials as normalized
descendants. Its restriction to degree ≤ d is determined by powers. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree
open JainA02FluxDeficit

variable {q F m d : ℕ} {u : FluxSpace q F}

theorem weight_eq (hd : d+2*m = (q+1)*F) :
    weightAt (N:=q) F Finset.univ m = (d : ℂ) := by
  rw [weightAt, Finset.card_univ, Fintype.card_fin, ← hd]
  push_cast
  ring

theorem descent_zero (hu : Channel m u) (hd : d+2*m = (q+1)*F)
    {j : ℕ} (hj : d < j) : descent (lowerFlux Finset.univ) j u = 0 := by
  let S : Finset (Fin (q+1)) := Finset.univ
  have h : descent (lowerFlux S) (j + (S.card*F+1)) u = 0 := by
    apply coeffVector_injective
    funext b
    rw [map_zero]
    exact lower_iter_zero_below S u _ b (by have := deficit_bound S b; omega)
  suffices ∀ k, descent (lowerFlux S) (j+k) u = 0 → descent (lowerFlux S) j u = 0 from
    this _ h
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hz
    apply ih
    by_contra hn
    have ht := first_zero_highest_integer _ _ _ (actual_flux_lie S) _ _ hu.1 hu.2 _ hn hz
    rw [weight_eq hd] at ht
    have : d = j+k := by exact_mod_cast ht
    omega

def lift (d : ℕ) (u : FluxSpace q F) : ℂ[X] →ₗ[ℂ] FluxSpace q F :=
  columns fun j => (d.descFactorial j : ℂ)⁻¹ • descent (lowerFlux Finset.univ) j u

theorem lift_X (d j : ℕ) (u : FluxSpace q F) :
    lift d u (X^j) = (d.descFactorial j : ℂ)⁻¹ • descent (lowerFlux Finset.univ) j u :=
  columns_X _ _

theorem lift_one (d : ℕ) (u : FluxSpace q F) : lift d u 1 = u := by
  simpa [descent] using lift_X d 0 u

def measure (d : ℕ) (u : FluxSpace q F) (w : Fin (q+1) → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  ((MvPolynomial.aeval w : P q →ₐ[ℂ] ℂ).toLinearMap.comp
    (FluxSpace q F).subtype).comp (lift d u)

theorem measure_apply (d : ℕ) (u : FluxSpace q F) (w : Fin (q+1) → ℂ) (g : ℂ[X]) :
    measure d u w g = MvPolynomial.eval w (lift d u g).val := rfl

theorem pencil_orbit (hu : Channel m u) (hd : d+2*m = (q+1)*F)
    (w : Fin (q+1) → ℂ) :
    pencil (measure d u w) d 1 X = orbit F w u.val := by
  ext j
  have hc := coeff_orbit w u j
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  by_cases hj : j ≤ d
  · rw [coeff_pencil _ _ _ hj, one_pow, one_mul, measure_apply, lift_X,
      Submodule.coe_smul_of_tower, Algebra.smul_def]
    change _ * MvPolynomial.eval w (MvPolynomial.C _ * _) = _
    rw [map_mul, MvPolynomial.eval_C, ← hc, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    have hb := choose_ne hj
    field_simp
    ring
  · rw [descent_zero hu hd (lt_of_not_ge hj)] at hc
    have hz : (orbit F w u.val).coeff j = 0 :=
      (mul_eq_zero.mp (by simpa using hc : (j.factorial : ℂ) * _ = 0)).resolve_left hf
    rw [hz, pencil, finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

/-- The actual finite sphere lowering exponential on the affine chart. -/
theorem lift_powers (hu : Channel m u) (hd : d+2*m = (q+1)*F) :
    OnPowers F d (measure d u) (fun z => MvPolynomial.eval z u.val) := by
  intro w t ht
  rw [← eval_pencil, pencil_orbit hu hd, eval_orbit u ht]

end
end FQHEResearch.JainA10Separation
