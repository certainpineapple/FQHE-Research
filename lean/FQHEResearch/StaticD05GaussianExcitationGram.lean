import FQHEResearch.StaticD05GaussianExcitation
import FQHEResearch.StaticD04PairFrame

/-! Exact Gaussian norm of the zero/one/two centre cyclotron rows
at arbitrary particle number. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {N : ℕ}

def guidingBracketValues (f g : P N) : ℂ :=
  guidingBracket (guidingValue f) (guidingValue g)

private theorem guidingBracketValues_symmetry (f g : P N) :
    guidingBracketValues f g = star (guidingBracketValues g f) :=
  guiding_bracket_swap _ _

private theorem guiding_value_deriv (i : Fin N) (f g : P N) :
    guidingBracketValues (X i*f) g = guidingBracketValues f (pderiv i g) := by
  unfold guidingBracketValues
  rw [guiding_bracket_values,guiding_bracket_values,inner_X]

theorem guiding_excitation_inner (i : Fin N) (m n : ℕ) (f g : P N) :
    guidingBracket (guidingExcitation i m f) (guidingExcitation i n g) =
      if m = n then (n.factorial : ℂ) * guidingBracketValues f g else 0 := by
  induction n generalizing m f g with
  | zero =>
    cases m with
    | zero => simp only [ite_true,Nat.factorial_zero,Nat.cast_one,one_mul]; rfl
    | succ m => exact guiding_bracket_high _ _ _ _
  | succ n ih =>
    cases m with
    | zero => exact guiding_bracket_low _ _ _ _
    | succ m =>
      rw [guiding_bracket_excitation,ih,ih,ih,guiding_value_deriv,Nat.factorial_succ]
      simp only [Nat.succ.injEq,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      by_cases h : m = n <;> simp [h]
      ring

def guidingCenterPacket (i : Fin N) (f g h : P N) :=
  guidingExcitation i 0 f + (pairRoot : ℂ) • guidingExcitation i 1 g + (1/2 : ℂ) • guidingExcitation i 2 h

theorem guiding_center_packet_inner (i : Fin N) (f g h : P N) :
    guidingBracket (guidingCenterPacket i f g h) (guidingCenterPacket i f g h) =
      guidingBracketValues f f + (1/2 : ℂ) * guidingBracketValues g g + (1/2 : ℂ) * guidingBracketValues h h := by
  have ha := guiding_mixed_excitation i 0 f
  have hb := (guiding_mixed_excitation i 1 g).scale (pairRoot : ℂ)
  have hc := (guiding_mixed_excitation i 2 h).scale (1/2 : ℂ)
  have hw : GuidingMixed (guidingCenterPacket i f g h) := (ha.add hb).add hc
  have split (F : GuidingValue N) (hf : GuidingMixed F) :
      guidingBracket F (guidingCenterPacket i f g h) = guidingBracket F (guidingExcitation i 0 f) +
      (pairRoot : ℂ) * guidingBracket F (guidingExcitation i 1 g) + 1/2 * guidingBracket F (guidingExcitation i 2 h) := by
    rw [guidingCenterPacket,guiding_bracket_add hf (ha.add hb) hc,guiding_bracket_add hf ha hb,
      guiding_bracket_scale,guiding_bracket_scale]
  rw [split _ hw,guiding_bracket_swap _ (guidingExcitation i 0 f),guiding_bracket_swap _ (guidingExcitation i 1 g),
    guiding_bracket_swap _ (guidingExcitation i 2 h),split _ ha,split _ (guiding_mixed_excitation _ _ _),
    split _ (guiding_mixed_excitation _ _ _)]
  have hr : (pairRoot : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,pair_root_sq]; push_cast; rfl
  have hs (x : P N) : starRingEnd ℂ (guidingBracketValues x x) = guidingBracketValues x x := (guidingBracketValues_symmetry _ _).symm
  simp only [guiding_excitation_inner,star_add,star_mul']
  norm_num [Nat.factorial,hs,show star (pairRoot : ℂ) = pairRoot from Complex.conj_ofReal _]
  linear_combination guidingBracketValues g g * hr

theorem guiding_center_packet_norm (i : Fin N) (f g h : P N) :
    (∫ u, ‖guidingCenterPacket i f g h u‖^2 ∂sphere N) =
      ‖f‖^2 + (1/2:ℝ)*‖g‖^2 + (1/2:ℝ)*‖h‖^2 := by
  apply Complex.ofReal_injective
  rw [guiding_bracket_sq,guiding_center_packet_inner]
  unfold guidingBracketValues
  simp only [guiding_bracket_values,inner_self_eq_norm_sq_to_K]
  push_cast
  ring_nf <;> rfl

end
end FQHEResearch.StaticD05.Sector
