import FQHEResearch.JainA05PairResidual
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Total-degree bounds under arbitrary identifications of variables.
A single scaling parameter measures the degree of a nonzero factor
without choosing a monomial order. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
namespace Radial

abbrev RingP (I : Type) := MvPolynomial I ℂ

variable {I J : Type}

noncomputable def scale : RingP I →+* Polynomial (RingP I) :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (X i) * Polynomial.X)

theorem scale_X (i : I) :
    scale (X i) = Polynomial.C (X i) * Polynomial.X := by simp [scale]

theorem scale_C (c : ℂ) : scale (C c : RingP I) = Polynomial.C (C c) := by simp [scale]

noncomputable def height (v : RingP I) := (scale v).natDegree

theorem scale_ne {v : RingP I} (h : v ≠ 0) : scale v ≠ 0 := by
  have he : (scale v).eval 1 = v := by
    clear h
    induction v using MvPolynomial.induction_on with
    | C c => simp [scale_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha => simp [map_mul, scale_X, ha]
  exact fun hz => h (by rw [← he, hz, Polynomial.eval_zero])

theorem height_mul [NoZeroDivisors (RingP I)] {v w : RingP I}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    height (v*w) = height v + height w := by
  rw [height, map_mul, Polynomial.natDegree_mul (scale_ne hv) (scale_ne hw)]
  rfl

theorem height_rename (ρ : I → J) (v : RingP I) : height (rename ρ v) ≤ height v := by
  have he : scale (rename ρ v) = (scale v).map (rename ρ).toRingHom := by
    induction v using MvPolynomial.induction_on with
    | C c => simp [scale_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha => simp [map_mul, scale_X, ha]
  rw [height, he]
  exact Polynomial.natDegree_map_le

theorem height_of_scale {v : RingP I} {d : ℕ} (hn : v ≠ 0)
    (h : scale v = Polynomial.C v * Polynomial.X^d) : height v = d := by
  rw [height, h, Polynomial.natDegree_C_mul_X_pow _ _ hn]

theorem scale_prod {E : Type} [Fintype E] (a b : E → I) (p : E → ℕ) :
    scale (∏ i, (X (a i) - X (b i)) ^ p i) =
    Polynomial.C (∏ i, (X (a i) - X (b i)) ^ p i) * Polynomial.X^(∑ i, p i) := by
  simp only [map_prod, map_pow, map_sub, scale_X, ← sub_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

end Radial
end FQHEResearch.ChargedB06
