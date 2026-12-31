import FQHEResearch.StaticD04Derivative

/-! The guiding-center number operator and the norm of a normalized
directional annihilation on a homogeneous polynomial. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped InnerProductSpace
noncomputable section

variable {s d : ℕ} {x : P s}

theorem grade_sum (hx : x.IsHomogeneous d) {m : Index s} (hm : coeff m x ≠ 0) :
    ∑ i, m i = d := by
  have h := hx hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
  · simpa using h
  · intro i
    simp

theorem number_coeff (i : Fin s) (m : Index s) (x : P s) :
    coeff m (X i * pderiv i x) = m i * coeff m x := by
  rw [coeff_X_mul']
  by_cases h : m i = 0
  · simp [Finsupp.mem_support_iff,h]
  rw [if_pos (Finsupp.mem_support_iff.mpr h), derivative_coeff, Finsupp.sub_add_single_one_cancel h,
    Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub (show 1 ≤ m i by omega)]
  push_cast
  ring

theorem number (hx : x.IsHomogeneous d) : (∑ i, X i * pderiv i x) = (d:ℂ) • x := by
  ext m
  simp only [coeff_sum, number_coeff, ← Finset.sum_mul, coeff_smul, smul_eq_mul]
  by_cases h : coeff m x = 0
  · simp [h]
  rw [← Nat.cast_sum, grade_sum hx h]

theorem derivative_mass (hx : x.IsHomogeneous d) :
    ∑ i, ‖pderiv i x‖^2 = d * ‖x‖^2 := by
  have h := congrArg (fun y => ⟪y,x⟫_ℂ) (number hx)
  simp only [sum_inner,inner_X,inner_self_eq_norm_sq_to_K, inner_smul_left,
    map_natCast] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

abbrev Axis (s : ℕ) := Fin s → ℝ

def dot (u v : Axis s) := ∑ i, u i * v i

def linear (v : Axis s) : P s := ∑ i, C (v i : ℂ) * X i

def lower (v : Axis s) : P s →ₗ[ℂ] P s := ∑ i, (v i : ℂ) • (pderiv i).toLinearMap

theorem lower_apply (v : Axis s) (x : P s) :
    lower v x = ∑ i, C (v i : ℂ) * pderiv i x := by
  simp [lower,LinearMap.sum_apply,C_mul']

theorem lower_bound (hx : x.IsHomogeneous d) (v : Axis s) :
    ‖lower v x‖^2 ≤ dot v v * (d * ‖x‖^2) := by
  rw [lower_apply, ← derivative_mass hx]
  have h := norm_sum_le (Finset.univ : Finset (Fin s)) fun i => C (v i : ℂ) * pderiv i x
  simp only [C_mul', norm_smul,Complex.norm_real,Real.norm_eq_abs] at h ⊢
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [sq_abs, dot, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |v i|) (fun i => ‖pderiv i x‖)

end
end FQHEResearch.StaticD04
