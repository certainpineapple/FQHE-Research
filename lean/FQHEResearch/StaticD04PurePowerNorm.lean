import FQHEResearch.StaticD04Leibniz

/-! The norm of a pure guiding power with no unit-vector assumption. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

theorem pure_power_norm_sq (v : Axis s) (n : ℕ) :
    ‖linear v ^ n‖^2 = (n.factorial : ℝ) * (dot v v)^n := by
  have h := fall_adjoint v n (1 : P s) (linear v^n)
  rw [mul_one,fall_power,Nat.descFactorial_self,Nat.sub_self,pow_zero,
    inner_smul_right] at h
  have hone : ⟪(1 : P s),1⟫_ℂ = 1 := by
    change ⟪monomial 0 (1:ℂ),1⟫_ℂ = 1
    rw [inner_monomial]
    simp [mass]
  rw [hone,mul_one] at h
  have hre : (⟪linear v ^ n,linear v ^ n⟫_ℂ).re = ‖linear v ^ n‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (linear v ^ n)).symm
  rw [← hre,h]
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [Complex.ofReal_re]

end
end FQHEResearch.StaticD04
