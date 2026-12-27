import FQHEResearch.JainA05SingleLiftScalar

/-! Exact one-pair restriction. The free E row supplies an arbitrary
power of the center without changing the normalization. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA02FiveShiftFactors (Eq14GroupedFactor)
open JainA02Eq15Product JainA05LocalRows JainA05FiveChart

variable {p : ℕ}

theorem factor_zero :
    atCenter 0 (Eq14GroupedFactor 1 3) = (∏ i : Fin 3, X i^2) * Delta 2^2 := by
  have h : (∏ e : CenterEdge 1,
      ((X (.inl e.val.2) - X (.inl e.val.1)) : Chart)^6) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    have he := e.prop
    omega
  rw [Eq14GroupedFactor,h,one_mul,Fintype.prod_prod_type,Fintype.prod_unique]
  simp [atCenter,Delta,← Finset.prod_pow,JainDifferencePrime.difference]

theorem input_factor (hp : 1 ≤ p) :
    input (p-1) 0 * atCenter 0 (Eq14GroupedFactor 1 3) = baseline p (p+1) := by
  rw [input_zero,factor_zero,baseline,baseline,mul_mul_mul_comm,
    ← Finset.prod_mul_distrib,← pow_add]
  simp_rw [← pow_add,show 2*(p-1)+2 = 2*p by omega,show p-1+2 = p+1 by omega]

theorem exact_constant (hp : 1 ≤ p) :
    ∃ Q : P 4, lift p 1 = Delta 4^(p-1)*Q ∧
      rename single Q = Eq14GroupedFactor 1 3 * C (scale p) := by
  obtain ⟨Q,a,hQ,h⟩ := constant_restriction hp
  have ha := marker_read hp
  have hc : atCenter 0 (C a) = C a := by simp [atCenter]
  rw [hQ,read_divided,h,map_mul,hc,← mul_assoc,input_factor hp,coeff_smul,mul_comm _ (C a),coeff_C_mul,
    (baseline_initial _ _).2,mul_one,smul_eq_mul] at ha
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p-1))) ha
  exact ⟨Q,hQ,by rw [h,he]⟩

noncomputable def center : Chart := X (.inl 0)

theorem exact_power (hp : 1 ≤ p) (k : ℕ) :
    ∃ Q : P 4, lift p (Polynomial.X^k) = Delta 4^(p-1)*Q ∧
      rename single Q = Eq14GroupedFactor 1 3 * (scale p • center^k) := by
  obtain ⟨Q,hQ,_⟩ := lift_residual hp (Polynomial.X^k)
  obtain ⟨R,hR,he⟩ := exact_constant hp
  refine ⟨Q,hQ,atCenter_ext ?_⟩
  intro w
  have H := first_lift hp w (Polynomial.X^k)
  rw [hQ,hR,read_divided,read_divided,he,Polynomial.eval_pow,Polynomial.eval_X,smul_comm (w^k)] at H
  have H' := smul_right_injective _ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero (p-1)) : ((p-1).factorial:ℂ) ≠ 0) H
  apply mul_left_cancel₀ (input_ne (p-1) w)
  rw [H']
  simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_pow]
  have hw : atCenter w center = C w := by simp [center,atCenter]
  have hc : atCenter w (C (scale p)) = C (scale p) := by simp [atCenter]
  rw [hw,hc]
  ring

end FQHEResearch.JainA05SingleLift