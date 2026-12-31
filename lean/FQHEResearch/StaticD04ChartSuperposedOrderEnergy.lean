import FQHEResearch.StaticD04ChartLabelledOrder
import FQHEResearch.StaticD04ChartLiteralJetLinear

/-! The unfiltered D05 contact expectation on a finite guiding sum is
the exact original labelled chart quadratic form at zero curvature. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD01 MeasureTheory
noncomputable section
variable {s : ℕ} {ι : Type} [Fintype ι]

def unfilteredContact (i j : Fin s) (p : ℕ) (F : Wave s) : ℝ :=
  (planeWeight p/2) * ∑ b : Pattern s,∑ o : Order p,
    if b i=false ∧ b j=false then
      ∫ u, ‖literalJet i j b (gaussian i u) o.val.1.val o.val.2.val F‖^2 ∂sphere s
    else 0

def superposedValue (i j : Fin s) (u : ι → Word s) (x : ι → ℝ)
    (b : Pattern s) (k h : ℕ) : Sector.GuidingValue s :=
  ∑ a,(x a:ℂ) • wordValue i j (u a) b k h

theorem superposed_value_literal {i j : Fin s} (hne : i≠j)
    (u : ι → Word s) (x : ι → ℝ) (b : Pattern s) (k h : ℕ) :
    superposedValue i j u x b k h =
      fun z=>literalJet i j b (gaussian i z) k h (guidingSuperpose u x) := by
  funext z
  rw [literal_superpose_jet hne]
  simp [superposedValue,wordValue,Finset.sum_apply,Pi.smul_apply]

theorem superposed_bracket {i j : Fin s} (hne : i≠j)
    (u : ι → Word s) (x : ι → ℝ) (b : Pattern s) (k h : ℕ) :
    Sector.guidingBracket (superposedValue i j u x b k h) (superposedValue i j u x b k h) =
      ∑ a,∑ d,(x a*x d:ℝ)*
        Sector.guidingBracket (wordValue i j (u a) b k h) (wordValue i j (u d) b k h) := by
  unfold superposedValue
  have hm (a : ι) : Sector.GuidingMixed ((x a:ℂ) • wordValue i j (u a) b k h) :=
    (word_value_mixed hne _ _ _ _).scale _
  rw [Sector.guiding_bracket_sum_left _ _ _ (fun a _=>hm a)
      (Sector.guiding_mixed_sum _ _ (fun a _=>hm a))]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Sector.guiding_bracket_sum_right _ _ _ (hm a) (fun d _=>hm d)]
  refine Finset.sum_congr rfl fun d _=>?_
  rw [Sector.guiding_bracket_scale]
  have he : Sector.guidingBracket ((x a:ℂ) • wordValue i j (u a) b k h)
      (wordValue i j (u d) b k h) =
      (x a:ℂ)*Sector.guidingBracket (wordValue i j (u a) b k h) (wordValue i j (u d) b k h) := by
    rw [Sector.guiding_bracket_swap,Sector.guiding_bracket_scale,star_mul']
    rw [← Sector.guiding_bracket_swap]
    simp [Complex.star_def]
    <;> ring
  rw [he]
  push_cast
  ring

theorem superposed_order_energy (e : StaticD01.Pair s)
    (u : ι → Word s) (x : ι → ℝ) (k h : ℕ) :
    (∑ b : Pattern s,if b e.val.1=false ∧ b e.val.2=false then
        ∫ z, ‖literalJet e.val.1 e.val.2 b (gaussian e.val.1 z) k h
          (guidingSuperpose u x)‖^2 ∂sphere s else 0) =
      2*quad (fun w v=>labelledOrder e w v k h) u x := by
  classical
  have hne := ne_of_lt e.property
  have he (b : Pattern s) :
      (∫ z, ‖literalJet e.val.1 e.val.2 b (gaussian e.val.1 z) k h
          (guidingSuperpose u x)‖^2 ∂sphere s) =
        ∑ a,∑ d,x a*x d*
          (Sector.guidingBracket (wordValue e.val.1 e.val.2 (u a) b k h)
            (wordValue e.val.1 e.val.2 (u d) b k h)).re := by
    have H := congrArg Complex.re (Sector.guiding_bracket_sq
      (superposedValue e.val.1 e.val.2 u x b k h))
    rw [superposed_value_literal hne] at H
    change _ = _ at H
    simp only [Complex.ofReal_re] at H
    rw [H,← superposed_value_literal hne, superposed_bracket hne]
    simp [Complex.re_sum,Complex.mul_re]
  simp only [he]
  have hd (b : Pattern s) :
      (if b e.val.1=false ∧ b e.val.2=false then
        ∑ a,∑ d,x a*x d*
          (Sector.guidingBracket (wordValue e.val.1 e.val.2 (u a) b k h)
            (wordValue e.val.1 e.val.2 (u d) b k h)).re else 0) =
      ∑ a,∑ d,x a*x d*(if b e.val.1=false ∧ b e.val.2=false then
          (Sector.guidingBracket (wordValue e.val.1 e.val.2 (u a) b k h)
            (wordValue e.val.1 e.val.2 (u d) b k h)).re else 0) := by
    split_ifs <;> simp
  simp only [hd]
  rw [Finset.sum_comm]
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _=>?_
  rw [← Finset.mul_sum,labelled_order_exact]
  ring

end
end FQHEResearch.StaticD05.ChartBinding
