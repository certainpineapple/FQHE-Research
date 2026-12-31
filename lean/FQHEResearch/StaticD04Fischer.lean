import FQHEResearch.StaticD03Displace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Algebraic Bargmann space with its Fischer inner product.
This is the complex coefficient model, without completing the space.
Every angular momentum sector used below is finite dimensional. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped ComplexConjugate InnerProductSpace
noncomputable section

variable {s : ℕ}

abbrev Index (s : ℕ) := Fin s →₀ ℕ

def mass (m : Index s) := ∏ i, (Nat.factorial (m i) : ℝ)

theorem mass_pos (m : Index s) : 0 < mass m :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

def pairing (x y : P s) :=
  ∑ m ∈ x.support, (mass m:ℂ) * conj (coeff m x) * coeff m y

theorem pairing_on {x y : P s} {S : Finset (Index s)} (hx : x.support ⊆ S) :
    pairing x y = ∑ m ∈ S, (mass m:ℂ) * conj (coeff m x) * coeff m y := by
  refine Finset.sum_subset hx fun m _ hm => ?_
  simp [not_mem_support_iff.mp hm]

theorem pairing_self (x : P s) :
    (pairing x x).re = ∑ m ∈ x.support, mass m * ‖coeff m x‖^2 := by
  unfold pairing
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem pairing_positive {x : P s} (hx : x ≠ 0) : 0 < (pairing x x).re := by
  rw [pairing_self]
  apply Finset.sum_pos
  · intro m hm
    exact mul_pos (mass_pos m) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mem_support_iff.mp hm)))
  · exact Finset.nonempty_iff_ne_empty.mpr (by simpa using hx)

def fischerCore (s : ℕ) : InnerProductSpace.Core ℂ (P s) where
  inner := pairing
  conj_inner_symm x y := by
    change conj (pairing y x) = pairing x y
    rw [pairing_on (show y.support ⊆ x.support ∪ y.support from Finset.subset_union_right),
      pairing_on (show x.support ⊆ x.support ∪ y.support from Finset.subset_union_left),map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  re_inner_nonneg x := by
    change 0 ≤ (pairing x x).re
    rw [pairing_self]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (mass_pos m).le (sq_nonneg _)
  add_left x y z := by
    change pairing (x+y) z = pairing x z + pairing y z
    rw [pairing_on support_add, pairing_on (show x.support ⊆ x.support ∪ y.support from Finset.subset_union_left),
      pairing_on (show y.support ⊆ x.support ∪ y.support from Finset.subset_union_right),← Finset.sum_add_distrib]
    simp only [coeff_add,map_add,mul_add,add_mul]
  smul_left x y c := by
    change pairing (c • x) y = conj c * pairing x y
    rw [pairing_on support_smul, pairing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [coeff_smul,smul_eq_mul,map_mul]
      ring
  definite x hx := by
    by_contra h
    exact (pairing_positive h).ne' (congrArg Complex.re hx)

scoped instance fischerNorm (s : ℕ) : NormedAddCommGroup (P s) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (P s) _ _ _ (fischerCore s)

scoped instance fischer (s : ℕ) : InnerProductSpace ℂ (P s) :=
  InnerProductSpace.ofCore (fischerCore s)

theorem inner_eq (x y : P s) : ⟪x,y⟫_ℂ = pairing x y := rfl

theorem norm_eq (x : P s) :
    ‖x‖^2 = ∑ m ∈ x.support, mass m * ‖coeff m x‖^2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).trans (pairing_self x)

end
end FQHEResearch.StaticD04
