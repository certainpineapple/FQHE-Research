import FQHEResearch.StaticD05Mixed

/-! Center excitation in a standard Gaussian coordinate. The
commutator with multiplication gives the normalization factorial. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def excitation (i : Fin 4) : ℕ → P 4 → FieldValue
  | 0, f => value f
  | n+1, f => star (value (X i)) * excitation i n f - excitation i n (pderiv i f)

variable (i : Fin 4) (n : ℕ) (f g : P 4)

theorem mixed_excitation : Mixed (excitation i n f) := by
  induction n generalizing f with
  | zero => exact mixed_value _
  | succ n ih => exact ((mixed_value _).conj.mul (ih f)).sub (ih _)

theorem excitation_add : excitation i n (f+g) = excitation i n f + excitation i n g := by
  induction n generalizing f g with
  | zero => funext u; simp [excitation,value]
  | succ n ih =>
    simp only [excitation,ih,map_add]
    ring

theorem excitation_comm :
    value (X i) * excitation i (n+1) f =
      excitation i (n+1) (X i*f) + ((n+1:ℂ) • excitation i n f) := by
  have hd (f : P 4) : pderiv i (X i*f) = f + X i * pderiv i f := by
    rw [pderiv_mul,pderiv_X_self,one_mul,add_comm]
  induction n generalizing f with
  | zero =>
    funext u
    simp only [excitation,value,hd,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,map_mul,map_add,
      smul_eq_mul,Nat.cast_zero]
    ring
  | succ n ih =>
    rw [excitation,excitation.eq_2 i (X i*f) (n+1),hd,excitation_add,mul_sub,mul_left_comm _ (star _),ih,ih]
    rw [excitation.eq_2 i f n]
    funext u
    simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Nat.cast_add,
      Nat.cast_one]
    ring

theorem bracket_excitation (m : ℕ) :
    bracket (excitation i (m+1) f) (excitation i (n+1) g) =
      bracket (excitation i (m+1) (X i*f)) (excitation i n g) +
      (m+1:ℂ) * bracket (excitation i m f) (excitation i n g) -
      bracket (excitation i (m+1) f) (excitation i n (pderiv i g)) := by
  rw [excitation.eq_2 i g n,bracket_sub (mixed_excitation _ _ _)
    ((mixed_value _).conj.mul (mixed_excitation _ _ _)) (mixed_excitation _ _ _),
    bracket_move,excitation_comm,bracket_swap (_+_),bracket_add (mixed_excitation _ _ _)
      (mixed_excitation _ _ _) ((mixed_excitation _ _ _).scale _),bracket_scale,star_add,
    star_mul',← bracket_swap,← bracket_swap]
  simp

theorem bracket_low :
    bracket (value f) (excitation i (n+1) g) = 0 := by
  have hm (f : P 4) : value (X i)*value f = value (X i*f) := by funext u; simp [value]
  induction n generalizing f g with
  | zero =>
    rw [excitation,bracket_sub (mixed_value _) ((mixed_value _).conj.mul
      (mixed_excitation _ _ _)) (mixed_excitation _ _ _),bracket_move,hm]
    exact sub_eq_zero.mpr (gaussian_deriv _ _ _)
  | succ n ih =>
    rw [excitation,bracket_sub (mixed_value _) ((mixed_value _).conj.mul
      (mixed_excitation _ _ _)) (mixed_excitation _ _ _),bracket_move,hm,ih,ih,sub_zero]

theorem bracket_high :
    bracket (excitation i (n+1) f) (value g) = 0 := by
  rw [bracket_swap,bracket_low,star_zero]

end
end FQHEResearch.StaticD05.Four
