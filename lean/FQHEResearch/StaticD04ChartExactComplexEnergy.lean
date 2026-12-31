import FQHEResearch.StaticD04ChartRealGramComplexSplit
import FQHEResearch.StaticD04ChartFixedLowest
import FQHEResearch.StaticD04ComplexSchurMinimum

/-! Exact physical complex quadratic form in the full occupation
coordinates. Real and imaginary components have exactly the same
original chart cost, with the same normalization. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD01 MeasureTheory
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem complex_signed_split (p : ℕ) (u : ι → Word (n+1)) (x : ι → ℂ) :
    complexSignedGuiding p u x =
      guidingSigned p u (fun a=>(x a).re) + Complex.I • guidingSigned p u (fun a=>(x a).im) := by
  funext b
  unfold complexSignedGuiding guidingSigned guidingSuperpose
  simp only [Pi.add_apply,Pi.smul_apply,Fintype.sum_prod_type,assign,signed,
    Complex.ofReal_mul,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun σ _=>?_
  rw [smul_smul,← add_smul]
  congr 1
  conv_lhs => rw [← Complex.re_add_im (x a)]
  ring

theorem real_chart_contact_add_imag {i j : Fin (n+1)} (hne : i≠j)
    (p : ℕ) (u : ι → Word (n+1)) (x y : ι → ℝ) :
    StaticD05.contact i j p (guidingSigned p u x + Complex.I • guidingSigned p u y) =
      StaticD05.contact i j p (guidingSigned p u x)+
        StaticD05.contact i j p (guidingSigned p u y) := by
  unfold StaticD05.contact
  rw [← mul_add,← Finset.sum_add_distrib]
  refine congrArg ((planeWeight p/2)*·) ?_
  refine Finset.sum_congr rfl fun b _=>?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _=>?_
  split_ifs
  · let k:=o.val.1.val
    let h:=o.val.2.val
    let F:=superposedValue i j (assign u) (signed (n+1) p x) b k h
    let G:=superposedValue i j (assign u) (signed (n+1) p y) b k h
    have hF := superposed_mixed hne (assign u) (signed (n+1) p x) b k h
    have hG := superposed_mixed hne (assign u) (signed (n+1) p y) b k h
    have hR := superposed_cross_real hne (assign u) (signed (n+1) p x)
      (signed (n+1) p y) b k h
    have hs := guiding_bracket_orthogonal_imag F G hF hG hR
    have hM (H : Sector.GuidingValue (n+1)) :
        (Sector.guidingBracket H H).re = ∫ z, ‖H z‖^2 ∂sphere (n+1) := by
      exact (congrArg Complex.re (Sector.guiding_bracket_sq H)).symm
    simp only [hM] at hs
    have hF' : F=fun z=>literalJet i j b (gaussian i z) k h (guidingSigned p u x) :=
      superposed_value_literal hne _ _ _ _ _
    have hG' : G=fun z=>literalJet i j b (gaussian i z) k h (guidingSigned p u y) :=
      superposed_value_literal hne _ _ _ _ _
    rw [hF',hG'] at hs
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs
    change (∫ z, ‖literalJet i j b (gaussian i z) k h
      (guidingSigned p u x+Complex.I • guidingSigned p u y)‖^2 ∂sphere (n+1)) =
      (∫ z, ‖literalJet i j b (gaussian i z) k h (guidingSigned p u x)‖^2 ∂sphere (n+1))+
      (∫ z, ‖literalJet i j b (gaussian i z) k h (guidingSigned p u y)‖^2 ∂sphere (n+1))
    simp only [map_add,map_smul,smul_eq_mul]
    exact hs
  · simp

def normalizedComplexGuiding (p : ℕ) (u : ι → Word (n+1)) (x : ι → ℂ) : Wave (n+1) :=
  (1/(Real.sqrt ((n+1).factorial:ℝ):ℂ)) • complexSignedGuiding p u x

theorem exact_complex_signed_energy (l : ℕ) (u : ι → Word (n+1)) (x : ι → ℂ) :
    (∑ e : StaticD01.Pair (n+1), StaticD05.contact e.val.1 e.val.2 (l+1)
      (normalizedComplexGuiding (l+1) u x)) =
      StaticD04.ChartBinding.complexCost (energy (l+1) u 0) x := by
  unfold StaticD04.ChartBinding.complexCost
  have he (e : StaticD01.Pair (n+1)) :
      StaticD05.contact e.val.1 e.val.2 (l+1) (normalizedComplexGuiding (l+1) u x)=
      StaticD05.contact e.val.1 e.val.2 (l+1) (normalizedGuiding (l+1) u (fun a=>(x a).re))+
      StaticD05.contact e.val.1 e.val.2 (l+1) (normalizedGuiding (l+1) u (fun a=>(x a).im)) := by
    unfold normalizedComplexGuiding normalizedGuiding
    rw [actual_contact_scale,complex_signed_split,real_chart_contact_add_imag (ne_of_lt e.property),
      actual_contact_scale,actual_contact_scale,mul_add]
  simp only [he,Finset.sum_add_distrib,exact_signed_chart_energy]

end
end FQHEResearch.StaticD05.ChartBinding
