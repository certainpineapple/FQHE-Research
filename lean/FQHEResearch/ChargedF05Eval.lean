import FQHEResearch.ChargedF05Clearing
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Real slices of complex polynomials and the endpoint weight in W.F. -/

open MvPolynomial Function
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows

variable {n p : ℕ}

def value (x : Fin (n+1) → ℝ) (F : P n) := eval (fun i => (x i : ℂ)) F

theorem continuous_value (F : P n) : Continuous (fun x => value x F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [value]; exact continuous_const
  | add f g hf hg => simpa only [value,map_add] using hf.add hg
  | mul_X f i hf =>
    simp only [value,map_mul,eval_X] at *
    exact hf.mul (Complex.continuous_ofReal.comp (continuous_apply _))

theorem value_partial (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (t : ℝ) (F : P n) :
    HasDerivAt (fun s : ℝ => value (update x i s) F)
      (value (update x i t) (chargedPartial i F)) t := by
  have hv (j : Fin (n+1)) : HasDerivAt (fun s : ℝ => value (update x i s) (X j))
      (value (update x i t) (chargedPartial i (X j))) t := by
    by_cases hj : j = i
    · subst j
      simpa [value,chargedPartial_X] using (hasDerivAt_id' t).ofReal_comp
    · simpa [value,chargedPartial_X,hj,update_of_ne hj] using hasDerivAt_const t (x j : ℂ)
  induction F using MvPolynomial.induction_on with
  | C c => simpa [value,chargedPartial_C] using hasDerivAt_const t c
  | add f g hf hg => simpa only [value,chargedPartial_add,map_add] using hf.add hg
  | mul_X f j hf =>
    simpa only [value,chargedPartial_mul,map_mul,map_add] using hf.mul (hv j)

def exponent (p : ℕ) := 2*(p : ℝ)-((p : ℝ)-1)/2

def rho (p : ℕ) (t : ℝ) := (t*(1-t)) ^ (exponent p - 2)

theorem exponent_gt (hp : 2 ≤ p) : 2 < exponent p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold exponent
  linarith

theorem exponent_coe (p : ℕ) : (exponent p : ℂ) = beta p := by
  simp [exponent,beta,c]

theorem continuous_rho (hp : 2 ≤ p) : Continuous (rho p) :=
  (continuous_id'.mul (continuous_const.sub continuous_id')).rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr (exponent_gt hp).le))

theorem Q_value (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    value x (Q i) = (x i : ℂ) * ((x i : ℂ)-1) := by simp [value,Q]

theorem Q_partial (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    value x (chargedPartial i (Q i)) = 2 * (x i : ℂ) - 1 := by
  have hone : chargedPartial i 1 = 0 := by simpa using chargedPartial_C i 1
  simp [value,Q,chargedPartial_mul,chargedPartial_sub,chargedPartial_X,hone]
  ring

end FQHEResearch.OrbitalWindow
