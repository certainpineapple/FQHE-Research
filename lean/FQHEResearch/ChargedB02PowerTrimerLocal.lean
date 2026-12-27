import FQHEResearch.ChargedB02PowerLinearFace

namespace FQHEResearch.PowerQP
open MvPolynomial

noncomputable def tripleEval (q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+3)) ℂ →ₗ[ℂ] MvPolynomial (Fin q) ℂ where
  toFun := chargedTripleSpecialize q w
  map_add' := map_add _
  map_smul' c H := by
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq,
      map_mul,chargedTripleSpecialize_C]

/-- An electron readout for each positive Vandermonde power.
At powers one and two this uses evaluation and the already verified cubic
coefficient respectively. At larger powers the sequential coefficient
uses the same total order 3p−3 but has a different lower-row weight. -/
noncomputable def trimerRead (p q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+3)) ℂ →ₗ[ℂ] MvPolynomial (Fin q) ℂ :=
  match p with
  | 0 | 1 => tripleEval q w
  | 2 => chargedQPTripleExtractLinear q w
  | k+3 => sequential k q w

noncomputable def beta (p : ℕ) : ℝ :=
  match p with
  | 0 | 1 => 0
  | 2 => 9/11
  | k+3 => ((2*(k+3):ℕ):ℝ)

noncomputable def alpha (p : ℕ) : ℂ :=
  match p with
  | 0 | 1 => 12
  | 2 => 132
  | k+3 => -2 * ((k+3).factorial:ℂ) * ((2*(k+3)).factorial:ℂ)

theorem alpha_ne (p : ℕ) : alpha p ≠ 0 := by
  match p with
  | 0 | 1 | 2 => norm_num [alpha]
  | k+3 =>
    rw [alpha]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The high row contributes only its second-derivative coefficient.
All first derivatives of the spectator cancel, even at p = 1. -/
theorem trimer_local (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (w : ℂ)
    (A B D E J K L : Polynomial ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    trimerRead p q w (ordered q A B 0 D E 0 J K L (chargedTripleLocalDelta q^p*H)) -
    trimerRead p q w (ordered q A B 0 J K L D E 0 (chargedTripleLocalDelta q^p*H)) -
    trimerRead p q w (ordered q D E 0 A B 0 J K L (chargedTripleLocalDelta q^p*H)) +
    trimerRead p q w (ordered q D E 0 J K L A B 0 (chargedTripleLocalDelta q^p*H)) +
    trimerRead p q w (ordered q J K L A B 0 D E 0 (chargedTripleLocalDelta q^p*H)) -
    trimerRead p q w (ordered q J K L D E 0 A B 0 (chargedTripleLocalDelta q^p*H)) =
      C (alpha p * ((A.eval w + (beta p:ℂ)*B.derivative.eval w)*E.eval w -
        (D.eval w + (beta p:ℂ)*E.derivative.eval w)*B.eval w)*L.eval w) *
      chargedTripleSpecialize q w H := by
  match p with
  | 0 => omega
  | 1 =>
    have ev (P : MvPolynomial (Fin (q+3)) ℂ) :
        trimerRead 1 q w P = chargedTripleSpecialize q w P := rfl
    simp only [pow_one,ev,linear_high_2,linear_high_1,linear_high_0,alpha,beta,
      Complex.ofReal_zero,zero_mul,add_zero,map_mul,map_neg,map_ofNat,map_sub]
    ring
  | 2 =>
    have ev (P : MvPolynomial (Fin (q+3)) ℂ) :
        trimerRead 2 q w P = chargedTripleExtract q w P := rfl
    have h := chargedTriplePhysical_reduction q w
      (Fin.cons A (Fin.cons D (Fin.cons J Fin.elim0)))
      (Fin.cons B (Fin.cons E (Fin.cons K Fin.elim0))) L H
    simpa only [ev,ordered,chargedTriplePhysicalAlternating,chargedQPTripleExtract_add,
      chargedQPTripleExtract_sub,Fin.cons_zero,Fin.cons_succ,alpha,beta,Complex.ofReal_div,
      Complex.ofReal_ofNat] using h
  | k+3 =>
    rw [trimerRead,alpha,beta,Complex.ofReal_natCast]
    simp only [sequential_low_pair,sequential_high_middle,sequential_high_first,
      map_neg,map_ofNat,map_mul,map_sub,map_add]
    ring

end FQHEResearch.PowerQP
