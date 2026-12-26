import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace FQHEResearch

/-- Coordinates of the N=6 and N=8 calibration columns in Paper I (19).
The coefficient computation and rank-two span of physical polynomials
are separate proof obligations. -/
def colU (x : ℝ) : ℝ × ℝ × ℝ := (0, x^2, 8-12*x)
def colV (x : ℝ) : ℝ × ℝ × ℝ := (x^2, -4*x^2, 32*x-16)
def normal (x : ℝ) : ℝ × ℝ × ℝ := (16*(x-1), 12*x-8, x^2)

def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1*v.2.2-u.2.2*v.2.1,
   u.2.2*v.1-u.1*v.2.2,
   u.1*v.2.1-u.2.1*v.1)

/-- Paper I (21), the polynomial continuation including x=0. -/
theorem normal_cross (x : ℝ) :
    cross3 (colV x) (colU x) =
      (x^2*(normal x).1, x^2*(normal x).2.1,
       x^2*(normal x).2.2) := by
  simp only [cross3, colV, colU, normal, Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

theorem normal_annihilates (x : ℝ) :
    dot3 (normal x) (colU x) = 0 ∧
    dot3 (normal x) (colV x) = 0 := by
  constructor <;> simp only [dot3, normal, colU, colV] <;> ring

/-- Paper I (20)-(22), change of coordinates and removal of p denominators.
Here t=3+1/p. No assumption of the physical span is made. -/
theorem normal_physical_coefficients (p a00 a01 a11 : ℝ) (hp : p ≠ 0) :
    let x := 3 + 1/p
    p^2 * dot3 (normal x)
      (a00, a01+(p+1)*a00, a11+(p+1)*a01-4*(p+1)*a00) =
    (3*p+1)^2*a11+(9*p^3+43*p^2+19*p+1)*a01
      -4*(p-1)^2*(2*p+1)*a00 := by
  dsimp [dot3, normal]
  field_simp [hp]
  <;> ring

end FQHEResearch
