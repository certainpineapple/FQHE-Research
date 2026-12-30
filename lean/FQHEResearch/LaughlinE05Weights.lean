import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Basic

/-! Coordinates X_i are the signed elementary functions (-1)^i e_i.
Working with integer weights makes all negative graded pieces zero. -/

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
noncomputable section

abbrev Coord (K : Type) [CommRing K] := MvPolynomial ℕ K
def wt (i : ℕ) : ℤ := i

variable {K : Type} [Field K] {m n : ℤ} {p q : Coord K}

abbrev Pure (n : ℤ) (p : Coord K) := IsWeightedHomogeneous wt p n
abbrev part (n : ℤ) : Coord K →ₗ[K] Coord K := weightedHomogeneousComponent wt n

theorem pure_zero (n : ℤ) : Pure n (0 : Coord K) :=
  isWeightedHomogeneous_zero _ _ _

theorem pure_neg (h : Pure n p) (hn : n < 0) : p = 0 := by
  ext e
  rw [coeff_zero]
  by_contra he
  have hp : 0 ≤ Finsupp.weight wt e := by
    rw [Finsupp.weight_apply]
    exact sum_nonneg fun i _ => nsmul_nonneg (show 0 ≤ wt i by unfold wt; omega) _
  rw [h he] at hp
  omega

theorem pure_cast (a : ℕ) : Pure 0 (a : Coord K) := by
  rw [← map_natCast (C (σ := ℕ) (R := K))]
  exact isWeightedHomogeneous_C _ _

theorem part_pure (n : ℤ) (p : Coord K) : Pure n (part n p) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem part_mul (hq : Pure m q) (n : ℤ) (p : Coord K) :
    part n (p*q) = part (n-m) p * q := by
  ext d
  rw [part,part,coeff_weightedHomogeneousComponent,coeff_mul,coeff_mul]
  split
  · rename_i hd
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have e : i+j=d := mem_antidiagonal.mp hij
    subst d
    rw [map_add] at hd
    dsimp only
    by_cases hj : coeff j q = 0
    · rw [hj,mul_zero,mul_zero]
    · rw [coeff_weightedHomogeneousComponent,if_pos (by have := hq hj; omega)]
  · rename_i hd
    symm
    apply sum_eq_zero
    rintro ⟨i,j⟩ hij
    have e : i+j=d := mem_antidiagonal.mp hij
    subst d
    rw [map_add] at hd
    dsimp only
    by_cases hj : coeff j q = 0
    · rw [hj,mul_zero]
    · rw [coeff_weightedHomogeneousComponent,if_neg (by have := hq hj; omega),zero_mul]

theorem pure_factor {q : Coord K} (h : Pure n (p*q)) (hq : Pure m q) (hne : q ≠ 0) :
    Pure (n-m) p := by
  have he : part (n-m) p = p := by
    apply mul_right_cancel₀ hne
    rw [← part_mul hq]
    exact h.weightedHomogeneousComponent_same
  rw [← he]
  exact part_pure _ _

end
end FQHEResearch.LaughlinE05
