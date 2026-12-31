import FQHEResearch.StaticD05GaussianMixedPair

/-! Arbitrary-particle mixed values; integrability is inherited from
the already accepted holomorphic Fischer identification. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD03.Plane StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {n : ℕ}

abbrev GuidingValue (n : ℕ) := Sample n → ℂ

def guidingValue (f : P n) : GuidingValue n := fun u => evaluate u f

def guidingBracket (F G : GuidingValue n) : ℂ :=
  ∫ u, star (F u) * G u ∂sphere n

inductive GuidingMixed : GuidingValue n → Prop
  | atom (f g : P n) : GuidingMixed (product f g)
  | add {F G : GuidingValue n} :
      GuidingMixed F → GuidingMixed G → GuidingMixed (F+G)

variable {F G H : GuidingValue n}

theorem GuidingMixed.integrable (h : GuidingMixed F) : Integrable F (sphere n) := by
  induction h with
  | atom f g => exact (identified f g).1
  | add _ _ hf hg => exact hf.add hg

theorem GuidingMixed.conj (h : GuidingMixed F) : GuidingMixed (star F) := by
  induction h with
  | atom f g =>
    rw [show star (product f g) = product g f by funext u; simp [product,mul_comm]]
    exact .atom _ _
  | add _ _ hf hg => rw [star_add]; exact hf.add hg

theorem GuidingMixed.mul (h : GuidingMixed F) (k : GuidingMixed G) :
    GuidingMixed (F*G) := by
  induction h with
  | add _ _ hf hg => rw [add_mul]; exact hf.add hg
  | atom f g =>
    induction k with
    | add _ _ hf hg => rw [mul_add]; exact hf.add hg
    | atom a b =>
      rw [show product f g * product a b = product (f*a) (g*b) by
        funext u; simp [product]; ring]
      exact .atom _ _

theorem guiding_mixed_value (f : P n) : GuidingMixed (guidingValue f) := by
  rw [show guidingValue f = product 1 f by funext u; simp [guidingValue,product]]
  exact .atom _ _

theorem GuidingMixed.scale (h : GuidingMixed F) (c : ℂ) : GuidingMixed (c • F) := by
  rw [show c • F = guidingValue (C c) * F by funext u; simp [guidingValue,evaluate]]
  exact (guiding_mixed_value _).mul h

theorem GuidingMixed.sub (h : GuidingMixed F) (k : GuidingMixed G) : GuidingMixed (F-G) := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa using k.scale (-1))

theorem guiding_bracket_swap (F G : GuidingValue n) :
    guidingBracket F G = star (guidingBracket G F) := by
  simp [guidingBracket,← integral_conj,mul_comm]

theorem guiding_bracket_add (f : GuidingMixed F) (g : GuidingMixed G) (h : GuidingMixed H) :
    guidingBracket F (G+H) = guidingBracket F G + guidingBracket F H := by
  simp only [guidingBracket,Pi.add_apply,mul_add]
  exact integral_add (f.conj.mul g).integrable (f.conj.mul h).integrable

theorem guiding_bracket_sub (f : GuidingMixed F) (g : GuidingMixed G) (h : GuidingMixed H) :
    guidingBracket F (G-H) = guidingBracket F G - guidingBracket F H := by
  simp only [guidingBracket,Pi.sub_apply,mul_sub]
  exact integral_sub (f.conj.mul g).integrable (f.conj.mul h).integrable

theorem guiding_bracket_scale (F G : GuidingValue n) (c : ℂ) :
    guidingBracket F (c • G) = c * guidingBracket F G := by
  simp only [guidingBracket,Pi.smul_apply,smul_eq_mul,mul_left_comm (star _),integral_const_mul]

theorem guiding_bracket_move (F G H : GuidingValue n) :
    guidingBracket F (star G * H) = guidingBracket (G*F) H := by
  simp [guidingBracket,mul_comm,mul_assoc,mul_left_comm]

theorem guiding_bracket_values (f g : P n) :
    guidingBracket (guidingValue f) (guidingValue g) = ⟪f,g⟫_ℂ :=
  (identified f g).2

theorem guiding_bracket_sq (F : GuidingValue n) :
    ((∫ u, ‖F u‖^2 ∂sphere n : ℝ) : ℂ) = guidingBracket F F := by
  rw [← integral_complex_ofReal,guidingBracket]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end
end FQHEResearch.StaticD05.Sector
