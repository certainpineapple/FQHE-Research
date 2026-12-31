import FQHEResearch.StaticD04RelativeJetMass

/-! Small exact operator-norm certificates for the p=2 contact.
Coefficients below are the squared relative Fock jet amplitudes,
not sampled matrix eigenvalues. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem sharp_ground_row (x y z w : P s) (A B C D : ℝ)
    (hx : ‖x‖^2=2*A) (hy : ‖y‖^2=2*B) (hz : ‖z‖^2=2*C)
    (hw : ‖w‖^2=3*D) :
    ‖x+y+z+w‖^2≤9*(A+B+C+D) := by
  have h : ‖x+y+z+w‖≤‖x‖+‖y‖+‖z‖+‖w‖ := by
    linarith [norm_add_le (x+y+z) w,norm_add_le (x+y) z,norm_add_le x y]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),
    sq_nonneg (‖y‖-‖z‖),sq_nonneg (3*‖x‖-2*‖w‖),
    sq_nonneg (3*‖y‖-2*‖w‖),sq_nonneg (3*‖z‖-2*‖w‖)]

theorem sharp_plus_row (x y : P s) (A B : ℝ)
    (hx : ‖x‖^2=A) (hy : ‖y‖^2=B) :
    ‖x+y‖^2≤2*(A+B) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem sharp_anti_row (x y z : P s) (A B C : ℝ)
    (hx : ‖x‖^2=A) (hy : ‖y‖^2=B) (hz : ‖z‖^2=2*C) :
    ‖x+y+z‖^2≤4*(A+B+C) := by
  have h : ‖x+y+z‖≤‖x‖+‖y‖+‖z‖ := by
    linarith [norm_add_le (x+y) z,norm_add_le x y]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (2*‖x‖-‖z‖),
    sq_nonneg (2*‖y‖-‖z‖)]

end
end FQHEResearch.StaticD05
