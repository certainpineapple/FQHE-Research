import FQHEResearch.ChargedB01ActualTensorIntegralBinding

namespace FQHEResearch
open Polynomial JainSphereChart JainSpherePhysicalRows
open scoped BigOperators

/-- Exact homogeneous evaluation of an affine polynomial of degree ≤ M. -/
noncomputable def chargedB01HomogeneousEval (M : ℕ) (p : ℂ[X]) (x φ : ℝ) : ℂ :=
  ∑ i : Fin (M+1),p.coeff i.val*hol (M-i.val) i.val x φ

theorem chargedB01HomogeneousEval_add (M : ℕ) (p v : ℂ[X]) (x φ : ℝ) :
    chargedB01HomogeneousEval M (p+v) x φ=
      chargedB01HomogeneousEval M p x φ+chargedB01HomogeneousEval M v x φ := by
  simp only [chargedB01HomogeneousEval,coeff_add,add_mul,Finset.sum_add_distrib]

theorem chargedB01HomogeneousEval_Cmul (M : ℕ) (c : ℂ) (p : ℂ[X]) (x φ : ℝ) :
    chargedB01HomogeneousEval M (C c*p) x φ=c*chargedB01HomogeneousEval M p x φ := by
  simp only [chargedB01HomogeneousEval,coeff_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem chargedB01HomogeneousEval_sum {I : Type*} (M : ℕ) (s : Finset I)
    (p : I→ℂ[X]) (x φ : ℝ) :
    chargedB01HomogeneousEval M (∑ i∈s,p i) x φ=
      ∑ i∈s,chargedB01HomogeneousEval M (p i) x φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chargedB01HomogeneousEval]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,chargedB01HomogeneousEval_add,ih]

theorem chargedB01HomogeneousEval_monomial (M k : ℕ) (hk : k≤M) (x φ : ℝ) :
    chargedB01HomogeneousEval M (X^k) x φ=hol (M-k) k x φ := by
  classical
  unfold chargedB01HomogeneousEval
  let i : Fin (M+1) := ⟨k,by omega⟩
  rw [Finset.sum_eq_single i]
  · simp [i,coeff_X_pow]
  · intro j hj hne
    have he : j.val≠k := by
      intro h
      exact hne (Fin.ext h)
    simp [coeff_X_pow,he,Ne.symm he]
  · simp

/-- Jastrow monomial multiplication before projection is exactly
homogeneous spinor multiplication on the sphere, for all bounded rows. -/
theorem chargedB01HomogeneousEval_mul_X (M P k : ℕ) (hk : k≤P)
    (p : ℂ[X]) (hp : p.natDegree≤M) (x φ : ℝ) :
    chargedB01HomogeneousEval (M+P) (p*X^k) x φ=
      chargedB01HomogeneousEval M p x φ*hol (P-k) k x φ := by
  classical
  have he := chargedCoefficientPolynomial_reconstruct (d:=M+1) p (by omega)
  conv_lhs => rw [←he]
  simp only [chargedCoefficientPolynomial,Finset.sum_mul,chargedB01HomogeneousEval_sum]
  unfold chargedB01HomogeneousEval at *
  -- Avoid a second large coefficient convolution: evaluate each
  -- homogeneous monomial separately using the proved monomial rule.
  change (∑ i : Fin (M+1),chargedB01HomogeneousEval (M+P) ((C (p.coeff i.val)*X^i.val)*X^k) x φ)=_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,←pow_add,chargedB01HomogeneousEval_Cmul,
    chargedB01HomogeneousEval_monomial _ _ (by omega),mul_assoc,hol_mul]
  congr 2 <;> omega

/-- The actual single-conjugate input row before multiplication by J². -/
noncomputable def chargedB01SpinorChart (m : ℕ) (f g : ℂ[X]) (x φ : ℝ) : ℂ :=
  star (hol 1 0 x φ)*chargedB01HomogeneousEval (m+1) f x φ+
  star (hol 0 1 x φ)*chargedB01HomogeneousEval (m+1) g x φ

theorem chargedB01InputMode_sum_row {I : Type*} (P m k : ℕ) (hk : k≤P)
    (f g : I→ℂ[X]) (r : I) (hfg : chargedB01SpinorBounds m (f r) (g r)) (x φ : ℝ) :
    (∑ l : chargedB01InputLabel (P+m),
      chargedB01InputWeight (P+m) f g r k l*rowInput (P+m) l.2.val l.1 x φ) =
      chargedB01SpinorChart m (f r) (g r) x φ*hol (P-k) k x φ := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,chargedB01InputWeight,rowInput,if_pos rfl,if_true,
    Bool.false_eq_true,if_false]
  have hf := (chargedQP_degree_iff_coeff (m+1) (f r)).2 hfg.1
  have hg := (chargedQP_degree_iff_coeff (m+1) (g r)).2 hfg.2
  have he (p : ℂ[X]) (c : ℂ) :
      (∑ i : Fin (P+m+2), (p*X^k).coeff i.val*
        (c*hol (P+m+1-i.val) i.val x φ)) =
      c*chargedB01HomogeneousEval (P+m+1) (p*X^k) x φ := by
    unfold chargedB01HomogeneousEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,he]
  have hm : P+m+1=m+1+P := by omega
  rw [hm,chargedB01HomogeneousEval_mul_X _ _ _ hk _ hf,
    chargedB01HomogeneousEval_mul_X _ _ _ hk _ hg]
  unfold chargedB01SpinorChart
  ring

end FQHEResearch
