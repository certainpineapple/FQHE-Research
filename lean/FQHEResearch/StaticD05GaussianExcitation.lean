import FQHEResearch.StaticD05GaussianMixedField

/-! Centre cyclotron excitation for arbitrary particle number,
with the exact Fischer adjunction from GaussianFive. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {n : ℕ}

private theorem guiding_value_deriv (i : Fin n) (f g : P n) :
    guidingBracket (guidingValue (X i*f)) (guidingValue g) =
      guidingBracket (guidingValue f) (guidingValue (pderiv i g)) := by
  rw [guiding_bracket_values,guiding_bracket_values,inner_X]

def guidingExcitation (i : Fin n) : ℕ → P n → GuidingValue n
  | 0, f => guidingValue f
  | n+1, f => star (guidingValue (X i)) * guidingExcitation i n f - guidingExcitation i n (pderiv i f)

variable (i : Fin n) (r : ℕ) (f g : P n)

theorem guiding_mixed_excitation : GuidingMixed (guidingExcitation i r f) := by
  induction r generalizing f with
  | zero => exact guiding_mixed_value _
  | succ r ih => exact ((guiding_mixed_value _).conj.mul (ih f)).sub (ih _)

theorem guiding_excitation_add : guidingExcitation i r (f+g) = guidingExcitation i r f + guidingExcitation i r g := by
  induction r generalizing f g with
  | zero => funext u; simp [guidingExcitation,guidingValue]
  | succ r ih =>
    simp only [guidingExcitation,ih,map_add]
    ring

theorem guiding_excitation_comm :
    guidingValue (X i) * guidingExcitation i (r+1) f =
      guidingExcitation i (r+1) (X i*f) + ((r+1:ℂ) • guidingExcitation i r f) := by
  have hd (f : P n) : pderiv i (X i*f) = f + X i * pderiv i f := by
    rw [pderiv_mul,pderiv_X_self,one_mul,add_comm]
  induction r generalizing f with
  | zero =>
    funext u
    simp only [guidingExcitation,guidingValue,hd,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,map_mul,map_add,
      smul_eq_mul,Nat.cast_zero]
    ring
  | succ r ih =>
    rw [guidingExcitation,guidingExcitation.eq_2 i (X i*f) (r+1),hd,guiding_excitation_add,mul_sub,mul_left_comm _ (star _),ih,ih]
    rw [guidingExcitation.eq_2 i f r]
    funext u
    simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Nat.cast_add,
      Nat.cast_one]
    ring

theorem guiding_bracket_excitation (m : ℕ) :
    guidingBracket (guidingExcitation i (m+1) f) (guidingExcitation i (r+1) g) =
      guidingBracket (guidingExcitation i (m+1) (X i*f)) (guidingExcitation i r g) +
      (m+1:ℂ) * guidingBracket (guidingExcitation i m f) (guidingExcitation i r g) -
      guidingBracket (guidingExcitation i (m+1) f) (guidingExcitation i r (pderiv i g)) := by
  rw [guidingExcitation.eq_2 i g r,guiding_bracket_sub (guiding_mixed_excitation _ _ _)
    ((guiding_mixed_value _).conj.mul (guiding_mixed_excitation _ _ _)) (guiding_mixed_excitation _ _ _),
    guiding_bracket_move,guiding_excitation_comm,guiding_bracket_swap (_+_),guiding_bracket_add (guiding_mixed_excitation _ _ _)
      (guiding_mixed_excitation _ _ _) ((guiding_mixed_excitation _ _ _).scale _),guiding_bracket_scale,star_add,
    star_mul',← guiding_bracket_swap,← guiding_bracket_swap]
  simp

theorem guiding_bracket_low :
    guidingBracket (guidingValue f) (guidingExcitation i (r+1) g) = 0 := by
  have hm (f : P n) : guidingValue (X i)*guidingValue f = guidingValue (X i*f) := by funext u; simp [guidingValue]
  induction r generalizing f g with
  | zero =>
    rw [guidingExcitation,guiding_bracket_sub (guiding_mixed_value _) ((guiding_mixed_value _).conj.mul
      (guiding_mixed_excitation _ _ _)) (guiding_mixed_excitation _ _ _),guiding_bracket_move,hm]
    exact sub_eq_zero.mpr (guiding_value_deriv _ _ _)
  | succ r ih =>
    rw [guidingExcitation,guiding_bracket_sub (guiding_mixed_value _) ((guiding_mixed_value _).conj.mul
      (guiding_mixed_excitation _ _ _)) (guiding_mixed_excitation _ _ _),guiding_bracket_move,hm,ih,ih,sub_zero]

theorem guiding_bracket_high :
    guidingBracket (guidingExcitation i (r+1) f) (guidingValue g) = 0 := by
  rw [guiding_bracket_swap,guiding_bracket_low,star_zero]

end
end FQHEResearch.StaticD05.Sector
