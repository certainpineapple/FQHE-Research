import FQHEResearch.StaticD04MatrixElement
import FQHEResearch.StaticD04Combinatorics

/-! Second bound of D.19, before summing the binomial expansion.
Every term contains at least n−r transverse annihilations. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial StaticD07
open scoped InnerProductSpace
noncomputable section

variable {s r n j d t : ℕ} {u v : Axis s} {x y : P s} {b : ℝ}

theorem crossing_factor (hu : dot u u = 1) (hv : dot v v = 1) (hb : 1-(dot u v)^2 = b)
    (hj : j ≤ r) (hx : x.IsHomogeneous d) (hy : y.IsHomogeneous t)
    (hx₀ : lower u x = 0) :
    (|dot u v|^j)^2 * (‖fall v (n-j) x‖ * ‖fall u (r-j) y‖)^2 ≤
      b^(n-r) * (d.descFactorial (n-j) * ‖x‖^2) * (t.descFactorial (r-j) * ‖y‖^2) := by
  have hp : 0 ≤ b := (dot_pos (v-dot u v • u)).trans_eq ((transverse_square v u hu hv).trans hb)
  have hc : (dot u v)^2 ≤ 1 := by linarith
  have h₁ := transverse_norm hu hv (n-j) hx hx₀
  have h₂ := fall_norm u (r-j) hy
  rw [hb,mul_assoc] at h₁
  rw [hu,one_pow,one_mul] at h₂
  rw [pow_right_comm,sq_abs,mul_pow]
  refine (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (sq_nonneg _) hc)).trans ?_
  exact mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp (by nlinarith : b ≤ 1) (Nat.sub_le_sub_left hj n))
    (by positivity))) h₂ (sq_nonneg _) (by positivity)

def leftCount (n t r j : ℕ) : ℝ := n.choose j * (t.choose (r-j) : ℝ)
def rightCount (n d r j : ℕ) : ℝ := r.choose j * (d.choose (n-j) : ℝ)

theorem crossing_square (hu : dot u u = 1) (hv : dot v v = 1) (hb : 1-(dot u v)^2 = b)
    (hj : j ≤ r) (hr : r ≤ n)
    (hx : x.IsHomogeneous d) (hy : y.IsHomogeneous t)
    (hx₀ : lower u x = 0) (hy₀ : lower v y = 0) :
    ‖summand u v r n x y j‖^2 ≤ leftCount n t r j * rightCount n d r j *
      (b^(n-r) * ‖linear u ^ r * x‖^2 * ‖linear v ^ n * y‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (summand_le u v r n x y j) 2).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (crossing_factor hu hv hb hj hx hy hx₀)
    (sq_nonneg _)).trans_eq ?_
  rw [leftCount,rightCount,occupied_norm hu r hx₀,occupied_norm hv n hy₀]
  have he := crossing_identity hj (hj.trans hr) d t
  linear_combination b^(n-r) * ‖x‖^2 * ‖y‖^2 * he

end
end FQHEResearch.StaticD04
