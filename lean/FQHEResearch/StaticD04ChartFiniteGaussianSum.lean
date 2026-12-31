import FQHEResearch.StaticD04ChartSideGram

/-! Finite mixed Gaussian sums are integrable and their actual
bracket expands to all cross terms. No interchange of an infinite sum. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem guiding_mixed_zero : GuidingMixed (0 : GuidingValue s) := by
  convert guiding_mixed_value (0:P s) using 1 <;> simp [guidingValue]

theorem guiding_mixed_sum {ι : Type} (T : Finset ι) (F : ι → GuidingValue s)
    (h : ∀ a∈T,GuidingMixed (F a)) : GuidingMixed (∑ a∈T,F a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using guiding_mixed_zero (s:=s)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb=>h b (Finset.mem_insert_of_mem hb))

theorem chart_center_mixed (i : Fin s) (w : StaticD03.Chart.Powers) (f : P s) :
    GuidingMixed (chartCenterValue i w f) := by
  rw [chart_center_scalar]
  have he : barGuiding i w.bar (X i^w.z*f) =
      product (X i^w.bar) (X i^w.z*f) := by
    funext u
    simp [barGuiding,product,map_pow,star_pow]
  rw [he]
  exact (GuidingMixed.atom _ _).scale _

theorem guiding_bracket_sum_right {ι : Type} (T : Finset ι)
    (F : GuidingValue s) (G : ι → GuidingValue s)
    (hf : GuidingMixed F) (hg : ∀ a∈T,GuidingMixed (G a)) :
    guidingBracket F (∑ a∈T,G a)=∑ a∈T,guidingBracket F (G a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [guidingBracket]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      guiding_bracket_add hf (hg a (Finset.mem_insert_self _ _))
        (guiding_mixed_sum T G fun b hb=>hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb=>hg b (Finset.mem_insert_of_mem hb)]

theorem guiding_bracket_sum_left {ι : Type} (T : Finset ι)
    (F : ι → GuidingValue s) (G : GuidingValue s)
    (hf : ∀ a∈T,GuidingMixed (F a)) (hg : GuidingMixed G) :
    guidingBracket (∑ a∈T,F a) G=∑ a∈T,guidingBracket (F a) G := by
  rw [guiding_bracket_swap,guiding_bracket_sum_right T G F hg hf]
  change (starRingEnd ℂ) (∑ a∈T,guidingBracket G (F a)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _=>(guiding_bracket_swap _ _).symm

end
end FQHEResearch.StaticD05.Sector

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart
noncomputable section
variable {s : ℕ}

theorem side_value_mixed {i j : Fin s} (hne : i≠j)
    (w : Word s) (b : Pattern s) (q : Side) (k h : ℕ) :
    Sector.GuidingMixed (sideValue i j w b q k h) := by
  classical
  rw [side_value_eq hne]
  split_ifs
  · exact (Sector.chart_center_mixed _ _ _).scale _
  · exact Sector.guiding_mixed_zero

end
end FQHEResearch.StaticD05.ChartBinding
