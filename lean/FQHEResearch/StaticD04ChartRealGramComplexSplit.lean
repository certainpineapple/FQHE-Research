import FQHEResearch.StaticD04ChartExactSignedEnergy
import FQHEResearch.StaticD04ChartComplexBasisSpan

/-! Complex lifts are unrestricted. Since every actual chart mixed
bracket is real, the imaginary component contributes a separate
nonnegative matrix cost, with no hidden interference term. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD01
noncomputable section
variable {s : ℕ} {ι : Type} [Fintype ι]

theorem word_bracket_real {i j : Fin s} (hne : i≠j)
    (w v : Word s) (b : Pattern s) (k h : ℕ) :
    (Sector.guidingBracket (wordValue i j w b k h) (wordValue i j v b k h)).im=0 := by
  rw [word_value_sum,word_value_sum,Sector.guiding_bracket_sum_left]
  · rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro q _
    rw [Sector.guiding_bracket_sum_right,Complex.im_sum]
    · apply Finset.sum_eq_zero
      intro r _
      rw [side_value_bracket hne]
      split_ifs <;> simp [Complex.mul_im]
    · exact side_value_mixed hne _ _ _ _ _
    · exact fun r _=>side_value_mixed hne _ _ _ _ _
  · exact fun q _=>side_value_mixed hne _ _ _ _ _
  · exact Sector.guiding_mixed_sum _ _ (fun r _=>side_value_mixed hne _ _ _ _ _)

theorem superposed_mixed {i j : Fin s} (hne : i≠j) (u : ι → Word s)
    (x : ι → ℝ) (b : Pattern s) (k h : ℕ) :
    Sector.GuidingMixed (superposedValue i j u x b k h) :=
  Sector.guiding_mixed_sum _ _ (fun a _=>(word_value_mixed hne _ _ _ _).scale _)

theorem superposed_cross_real {i j : Fin s} (hne : i≠j)
    (u : ι → Word s) (x y : ι → ℝ) (b : Pattern s) (k h : ℕ) :
    (Sector.guidingBracket (superposedValue i j u x b k h)
      (superposedValue i j u y b k h)).im=0 := by
  unfold superposedValue
  rw [Sector.guiding_bracket_sum_left,Complex.im_sum]
  · apply Finset.sum_eq_zero
    intro a _
    rw [Sector.guiding_bracket_sum_right,Complex.im_sum]
    · apply Finset.sum_eq_zero
      intro d _
      rw [Sector.guiding_bracket_scale,Sector.guiding_bracket_swap
        ((x a:ℂ) • wordValue i j (u a) b k h),Sector.guiding_bracket_scale,star_mul']
      simp [Complex.star_def,Complex.mul_im,word_bracket_real hne]
    · exact (word_value_mixed hne _ _ _ _).scale _
    · exact fun d _=>(word_value_mixed hne _ _ _ _).scale _
  · exact fun a _=>(word_value_mixed hne _ _ _ _).scale _
  · exact Sector.guiding_mixed_sum _ _ (fun d _=>(word_value_mixed hne _ _ _ _).scale _)

theorem guiding_bracket_orthogonal_imag (F G : Sector.GuidingValue s)
    (hf : Sector.GuidingMixed F) (hg : Sector.GuidingMixed G)
    (hr : (Sector.guidingBracket F G).im=0) :
    (Sector.guidingBracket (F+Complex.I • G) (F+Complex.I • G)).re =
      (Sector.guidingBracket F F).re+(Sector.guidingBracket G G).re := by
  have hGi := hg.scale Complex.I
  rw [Sector.guiding_bracket_add (hf.add hGi) hf hGi]
  have hl (H : Sector.GuidingValue s) (hh : Sector.GuidingMixed H) :
      Sector.guidingBracket (F+Complex.I • G) H =
        Sector.guidingBracket F H+Sector.guidingBracket (Complex.I • G) H := by
    rw [Sector.guiding_bracket_swap _ H,Sector.guiding_bracket_add hh hf hGi,star_add,
      ← Sector.guiding_bracket_swap F H,← Sector.guiding_bracket_swap (Complex.I • G) H]
  rw [hl F hf,hl _ hGi]
  rw [Sector.guiding_bracket_scale,Sector.guiding_bracket_scale]
  have hin (H : Sector.GuidingValue s) :
      Sector.guidingBracket (Complex.I • G) H =
        star Complex.I*Sector.guidingBracket G H := by
    rw [Sector.guiding_bracket_swap _ H,Sector.guiding_bracket_scale,star_mul',
      ← Sector.guiding_bracket_swap G H]
  rw [hin,hin,Sector.guiding_bracket_swap G F]
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im,hr]

end
end FQHEResearch.StaticD05.ChartBinding
