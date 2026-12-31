import FQHEResearch.StaticD05Raising
import FQHEResearch.StaticD05ChartNorm

/-! The center excitations of levels zero, one, and two in D.2
are orthogonal even when their guiding polynomials differ. -/

namespace FQHEResearch.StaticD05.Four
open MeasureTheory StaticD03.Plane StaticD01
noncomputable section

theorem excitation_inner (i : Fin 4) (m n : ℕ) (f g : P 4) :
    bracket (excitation i m f) (excitation i n g) =
      if m = n then (n.factorial : ℂ) * scalar f g else 0 := by
  induction n generalizing m f g with
  | zero =>
    cases m with
    | zero => simp only [ite_true,Nat.factorial_zero,Nat.cast_one,one_mul]; rfl
    | succ m => exact bracket_high _ _ _ _
  | succ n ih =>
    cases m with
    | zero => exact bracket_low _ _ _ _
    | succ m =>
      rw [bracket_excitation,ih,ih,ih,gaussian_deriv,Nat.factorial_succ]
      simp only [Nat.succ.injEq,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      by_cases h : m = n <;> simp [h]
      ring

def centerPacket (i : Fin 4) (f g h : P 4) :=
  excitation i 0 f + (halfRoot : ℂ) • excitation i 1 g + (1/2 : ℂ) • excitation i 2 h

theorem centerPacket_inner (i : Fin 4) (f g h : P 4) :
    bracket (centerPacket i f g h) (centerPacket i f g h) =
      scalar f f + (1/2 : ℂ) * scalar g g + (1/2 : ℂ) * scalar h h := by
  have ha := mixed_excitation i 0 f
  have hb := (mixed_excitation i 1 g).scale (halfRoot : ℂ)
  have hc := (mixed_excitation i 2 h).scale (1/2 : ℂ)
  have hw : Mixed (centerPacket i f g h) := (ha.add hb).add hc
  have split (F : FieldValue) (hf : Mixed F) :
      bracket F (centerPacket i f g h) = bracket F (excitation i 0 f) +
      (halfRoot : ℂ) * bracket F (excitation i 1 g) + 1/2 * bracket F (excitation i 2 h) := by
    rw [centerPacket,bracket_add hf (ha.add hb) hc,bracket_add hf ha hb,
      bracket_scale,bracket_scale]
  rw [split _ hw,bracket_swap _ (excitation i 0 f),bracket_swap _ (excitation i 1 g),
    bracket_swap _ (excitation i 2 h),split _ ha,split _ (mixed_excitation _ _ _),
    split _ (mixed_excitation _ _ _)]
  have hr : (halfRoot : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,halfRoot_sq]; push_cast; rfl
  have hs (x : P 4) : starRingEnd ℂ (scalar x x) = scalar x x := (scalar_symmetry _ _).symm
  simp only [excitation_inner,star_add,star_mul']
  norm_num [Nat.factorial,hs,show star (halfRoot : ℂ) = halfRoot from Complex.conj_ofReal _]
  linear_combination scalar g g * hr

theorem bracket_sq (F : FieldValue) :
    ((∫ u, ‖F u‖^2 ∂sphere 4 : ℝ) : ℂ) = bracket F F := by
  rw [← integral_complex_ofReal,bracket]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end
end FQHEResearch.StaticD05.Four
