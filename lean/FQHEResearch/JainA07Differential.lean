import FQHEResearch.JainA07Coincide
import FQHEResearch.JainA07Section

/-! Paper I, Eq. (108). The local contact is a sum of ordinary
ordered derivatives with factorial ratios for the physical flux.
All derivatives precede evaluation at a common coordinate. -/

open MvPolynomial
open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02PhysicalAdjoint
open JainA02FluxHilbert JainA02PhysicalHilbert JainA02GlobalRaise JainA06

variable {k M : ℕ}

noncomputable def ratio (a : Config k M) : ℂ :=
  ∏ i, ((M - (a i).val).factorial:ℂ) / (M.factorial:ℂ)

theorem ratio_normalized (a : Config k M) :
    ratio a * factorials (configExponent a) = configWeight k M a := by
  rw [ratio,factorials,configWeight,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hle : (a i).val ≤ M := Nat.le_of_lt_succ (a i).isLt
  have hm : (M.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (M.choose (a i).val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [orbitalWeight,show configExponent a i = (a i).val from rfl]
  have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_factorial_mul_factorial hle)
  push_cast at h
  field_simp
  linear_combination h

noncomputable def polynomial (f : H k M) : FluxSpace k M := (physicalEquiv k M).symm f

noncomputable def differential (q : Direction k M) (F : P k) : Polynomial ℂ :=
  ∑ a : Config k M,
    Polynomial.C (conj (coeffVector (polynomial q.v) a) * ratio a) *
      coincide (jet (configExponent a) F)

theorem differential_zero (q : Direction k M) (x : H k M) :
    (differential q (polynomial x).val).coeff 0 = @inner ℂ _ _ q.v x := by
  have he : @inner ℂ _ _ q.v x = weightedInner (polynomial q.v) (polynomial x) := by
    rw [← physical_inner,polynomial,polynomial,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [he,differential,Polynomial.finset_sum_coeff,weightedInner]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_C_mul,coincide_zero,jet_zero,← ratio_normalized]
  change _ = conj _ * _ * coeff (configExponent a) (polynomial x).val
  ring

theorem differential_derivative (q : Direction k M) (F : P k) :
    Polynomial.derivative (differential q F) = differential q (globalRaise F) := by
  simp only [differential,map_sum,Polynomial.derivative_C_mul,coincide_derivative,jet_raise]

theorem polynomial_raise (x : H k M) :
    (polynomial (transport (raiseFlux Finset.univ) x)).val = globalRaise (polynomial x).val := by
  obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective x
  rw [polynomial,transport_apply,LinearEquiv.symm_apply_apply,polynomial,LinearEquiv.symm_apply_apply]
  rfl

end FQHEResearch.JainA07