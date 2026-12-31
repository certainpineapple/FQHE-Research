import FQHEResearch.StaticD05Adjunction

/-! Integrability and sesquilinearity for arbitrary products of
holomorphic and antiholomorphic polynomial evaluations. -/

namespace FQHEResearch.StaticD05.Four
open MeasureTheory StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

abbrev FieldValue := Sample 4 → ℂ
def value (f : P 4) : FieldValue := fun u => atSample u f
def bracket (F G : FieldValue) : ℂ := ∫ u, star (F u) * G u ∂sphere 4

inductive Mixed : FieldValue → Prop
  | atom (a b : P 4) : Mixed (kernel a b)
  | add {F G} : Mixed F → Mixed G → Mixed (F+G)

variable {F G H : FieldValue}

theorem Mixed.integrable (h : Mixed F) : Integrable F (sphere 4) := by
  induction h with
  | atom => exact kernel_integrable _ _
  | add _ _ a b => exact a.add b

theorem Mixed.conj (h : Mixed F) : Mixed (star F) := by
  induction h with
  | atom a b =>
    rw [show star (kernel a b) = kernel b a by funext u; simp [kernel,mul_comm]]
    exact .atom _ _
  | add _ _ a b => rw [star_add]; exact a.add b

theorem Mixed.mul (h : Mixed F) (k : Mixed G) : Mixed (F * G) := by
  induction h with
  | add _ _ a b => rw [add_mul]; exact a.add b
  | atom a b =>
    induction k with
    | add _ _ c d => rw [mul_add]; exact c.add d
    | atom c d =>
      rw [show kernel a b * kernel c d = kernel (a*c) (b*d) by
        funext u; simp [kernel]; ring]
      exact .atom _ _

theorem mixed_value (f : P 4) : Mixed (value f) := by
  rw [show value f = kernel 1 f by funext u; simp [value,kernel]]
  exact .atom _ _

theorem Mixed.scale (h : Mixed F) (c : ℂ) : Mixed (c • F) := by
  rw [show c • F = value (C c) * F by funext u; simp [value,atSample]]
  exact (mixed_value _).mul h

theorem Mixed.sub (h : Mixed F) (k : Mixed G) : Mixed (F - G) := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa using k.scale (-1))

theorem bracket_swap (F G : FieldValue) : bracket F G = star (bracket G F) := by
  simp [bracket,← integral_conj,mul_comm]

theorem bracket_add (f : Mixed F) (g : Mixed G) (h : Mixed H) :
    bracket F (G+H) = bracket F G + bracket F H := by
  simp only [bracket,Pi.add_apply,mul_add]
  exact integral_add (f.conj.mul g).integrable (f.conj.mul h).integrable

theorem bracket_sub (f : Mixed F) (g : Mixed G) (h : Mixed H) :
    bracket F (G-H) = bracket F G - bracket F H := by
  simp only [bracket,Pi.sub_apply,mul_sub]
  exact integral_sub (f.conj.mul g).integrable (f.conj.mul h).integrable

theorem bracket_scale (F G : FieldValue) (c : ℂ) :
    bracket F (c • G) = c * bracket F G := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,mul_left_comm (star _),integral_const_mul]

theorem bracket_move (F G H : FieldValue) :
    bracket F (star G * H) = bracket (G * F) H := by
  simp [bracket,mul_comm,mul_assoc,mul_left_comm]

end
end FQHEResearch.StaticD05.Four
