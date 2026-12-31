import FQHEResearch.StaticD05Adjunction
import FQHEResearch.StaticD05Contraction
import FQHEResearch.StaticD06Fischer

/-! The normalized ordered-derivative pairing is the Gaussian integral
on each homogeneous relative block, also after a linear substitution. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
open StaticD06 (pairing pairing_X)
open scoped InnerProductSpace
noncomputable section

def Calibrated (d : ℕ) (f : P 4) : Prop := ∀ g, scalar f g = pairing d f g

theorem calibrated_const (c : ℂ) : Calibrated 0 (C c) := by
  intro g
  have h : scalar (C c) g = star c * constantCoeff g := by
    induction g using MvPolynomial.induction_on' with
    | add _ _ a b => rw [scalar_add_right,a,b,map_add,mul_add]
    | monomial m a =>
      rw [C_apply,monomial_scalar,constantCoeff_monomial]
      by_cases hm : m = 0
      · simp [hm]
      simp [hm,Ne.symm hm]
  rw [h,pairing,PiLp.inner_apply,Fintype.sum_unique]
  change _ = (constantCoeff g * star (constantCoeff (C c : P 4))) / _
  simp [mul_comm]

variable {d : ℕ} {f g : P 4}

theorem Calibrated.add (hf : Calibrated d f) (hg : Calibrated d g) : Calibrated d (f+g) := by
  intro x
  rw [scalar_add_left,hf x,hg x]
  simp only [pairing,map_add,inner_add_left,add_div]

theorem Calibrated.scale (hf : Calibrated d f) (c : ℂ) : Calibrated d (C c*f) := by
  intro x
  rw [scalar_const_left,hf x,← smul_eq_C_mul,pairing,pairing,map_smul,inner_smul_left,
    mul_div_assoc,Complex.star_def]

theorem Calibrated.coord (hf : Calibrated d f) (v : Direction) :
    Calibrated (d+1) (coordinate v * f) := by
  rw [coordinate,Finset.sum_mul]
  intro x
  rw [scalar_sum]
  conv_rhs => rw [pairing,map_sum,sum_inner,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  have h : Calibrated (d+1) (X i * f) := fun y => by rw [gaussian_deriv,pairing_X,hf]
  exact h.scale _ x

theorem calibrated_rotate (A : Change) (hf : Relative 4 d f) : Calibrated d (rotate A f) := by
  induction hf with
  | const c => rw [rotate_C]; exact calibrated_const _
  | zero d => intro x; simp [scalar,kernel,pairing]
  | add _ _ a b => rw [map_add]; exact a.add b
  | step i j _ h =>
    rw [map_mul,map_sub,rotate_X,rotate_X,sub_mul,sub_eq_add_neg]
    exact (h.coord _).add (by simpa using (h.coord (A i)).scale (-1))

end
end FQHEResearch.StaticD05.Four
