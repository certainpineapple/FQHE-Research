import FQHEResearch.StaticD04Leibniz

/-! An exact matrix element for two occupied directions. Both
residual vectors may be arbitrary polynomials in the other modes. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped InnerProductSpace
noncomputable section

variable {s : ℕ} {u v : Axis s} {x y : P s}

def summand (u v : Axis s) (r n : ℕ) (x y : P s) (j : ℕ) :=
  ((r.choose j:ℂ) * n.descFactorial j * (dot u v:ℂ)^j) *
    ⟪fall v (n-j) x, fall u (r-j) y⟫_ℂ

theorem right_adjoint (v : Axis s) (k : ℕ) (x y : P s) :
    ⟪x,linear v ^ k * y⟫_ℂ = ⟪fall v k x,y⟫_ℂ := by
  rw [← inner_conj_symm, fall_adjoint, inner_conj_symm]

theorem matrix_element (u v : Axis s) (r n : ℕ) (x y : P s) :
    ⟪linear u ^ r * x,linear v ^ n * y⟫_ℂ =
      ∑ j ∈ Finset.range (r+1), summand u v r n x y j := by
  rw [fall_adjoint,leibniz,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fall_power,smul_mul_assoc,← Nat.cast_smul_eq_nsmul ℂ, inner_smul_right,
    inner_smul_right, right_adjoint, summand]
  ring

theorem summand_le (u v : Axis s) (r n : ℕ) (x y : P s) (j : ℕ) :
    ‖summand u v r n x y j‖ ≤
      (r.choose j:ℝ) * n.descFactorial j * |dot u v|^j *
        (‖fall v (n-j) x‖ * ‖fall u (r-j) y‖) := by
  simp only [summand,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)

theorem transverse_square (v u : Axis s) (hu : dot u u = 1) (hv : dot v v = 1) :
    dot (v-dot u v • u) (v-dot u v • u) = 1-(dot u v)^2 := by
  have ht (i : Fin s) :
      (v-dot u v • u) i * (v-dot u v • u) i =
      v i * v i - 2 * dot u v * (u i * v i) + (dot u v)^2 * (u i * u i) := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [dot]
  simp_rw [ht]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change dot v v - 2 * dot u v * dot u v + dot u v ^2 * dot u u = _
  rw [hu,hv]
  ring

theorem transverse_norm {d : ℕ} (hu : dot u u = 1) (hv : dot v v = 1) (k : ℕ)
    (hx : x.IsHomogeneous d) (hz : lower u x = 0) :
    ‖fall v k x‖^2 ≤ (1-(dot u v)^2)^k * d.descFactorial k * ‖x‖^2 := by
  have h := fall_norm (v-dot u v • u) k hx
  rwa [fall_sub _ _ _ _ hz,transverse_square _ _ hu hv] at h

end
end FQHEResearch.StaticD04
