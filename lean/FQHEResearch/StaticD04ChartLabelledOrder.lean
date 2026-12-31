import FQHEResearch.StaticD04ChartFiniteGaussianSum
import FQHEResearch.StaticD04ChartSpectatorPatternSum

/-! Complete labelled single-order contact matrix in the actual
D05 Gaussian measure. The original chart pair row includes the
spectator orbital contraction; the extra centre factor is exactly 2. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD01
noncomputable section
variable {s : ℕ}

def wordValue (i j : Fin s) (w : Word s) (b : Pattern s)
    (k h : ℕ) : Sector.GuidingValue s :=
  fun u=>chartWordJet i j w b (gaussian i u) k h

theorem word_value_sum (i j : Fin s) (w : Word s) (b : Pattern s)
    (k h : ℕ) :
    wordValue i j w b k h = ∑ q : Side,sideValue i j w b q k h := by
  funext u
  simp [wordValue,chartWordJet,sideValue,Finset.sum_mul,Finset.sum_apply]

theorem word_value_mixed {i j : Fin s} (hne : i≠j) (w : Word s)
    (b : Pattern s) (k h : ℕ) : Sector.GuidingMixed (wordValue i j w b k h) := by
  rw [word_value_sum]
  exact Sector.guiding_mixed_sum Finset.univ _ fun _ _=>side_value_mixed hne _ _ _ _ _

def labelledOrder (e : StaticD01.Pair s) (w v : Word s) (k h : ℕ) : ℝ :=
  (∑ q : Side,∑ r : Side,scale (extract w e) q 0 * scale (extract v e) r 0 *
    overlap (StaticD03.Chart.monomial (extract w e) q)
      (StaticD03.Chart.monomial (extract v e) r) k h 0) *
      ∏ r,spectator w v e r 0

theorem labelled_order_exact (e : StaticD01.Pair s)
    (w v : Word s) (k h : ℕ) :
    (∑ b : Pattern s, if b e.val.1=false ∧ b e.val.2=false then
      (Sector.guidingBracket (wordValue e.val.1 e.val.2 w b k h)
        (wordValue e.val.1 e.val.2 v b k h)).re else 0) =
      2*labelledOrder e w v k h := by
  classical
  let i:=e.val.1
  let j:=e.val.2
  have hne : i≠j := ne_of_lt e.property
  change (∑ b : Pattern s,if b i=false ∧ b j=false then
      (Sector.guidingBracket (wordValue i j w b k h)
        (wordValue i j v b k h)).re else 0)=_
  have he (b : Pattern s) :
      Sector.guidingBracket (wordValue i j w b k h) (wordValue i j v b k h) =
        ∑ q : Side,∑ r : Side,
          Sector.guidingBracket (sideValue i j w b q k h) (sideValue i j v b r k h) := by
    rw [word_value_sum,word_value_sum,Sector.guiding_bracket_sum_left]
    · exact Finset.sum_congr rfl fun q _ =>
        Sector.guiding_bracket_sum_right _ _ _ (side_value_mixed hne _ _ _ _ _)
          (fun _ _=>side_value_mixed hne _ _ _ _ _)
    · exact fun _ _=>side_value_mixed hne _ _ _ _ _
    · exact Sector.guiding_mixed_sum _ _ (fun _ _=>side_value_mixed hne _ _ _ _ _)
  have ht (b : Pattern s) : (if b i=false ∧ b j=false then
      ∑ q : Side,∑ r : Side,
        (Sector.guidingBracket (sideValue i j w b q k h) (sideValue i j v b r k h)).re
      else 0) = ∑ q : Side,∑ r : Side,
        if b i=false ∧ b j=false then
          (Sector.guidingBracket (sideValue i j w b q k h) (sideValue i j v b r k h)).re else 0 := by
    split_ifs <;> simp [*]
  have hsum : (∑ b : Pattern s,if b i=false ∧ b j=false then
      (Sector.guidingBracket (wordValue i j w b k h) (wordValue i j v b k h)).re else 0) =
      ∑ b : Pattern s,∑ q : Side,∑ r : Side,
        if b i=false ∧ b j=false then
          (Sector.guidingBracket (sideValue i j w b q k h) (sideValue i j v b r k h)).re else 0 := by
    refine Finset.sum_congr rfl fun b _=>?_
    simp only [he b,Complex.re_sum]
    exact ht b
  rw [hsum]
  rw [Finset.sum_comm]
  unfold labelledOrder
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _=>?_
  rw [Finset.sum_comm,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _=>?_
  have hp (b : Pattern s) :
      (if b i=false ∧ b j=false then
        (Sector.guidingBracket (sideValue i j w b q k h)
          (sideValue i j v b r k h)).re else 0) =
      if b i=false ∧ b j=false ∧ outsidePattern i j w b ∧
          outsidePattern i j v b ∧ outsidePowers i j w=outsidePowers i j v then
        (2*sideCoeff i j w q k h*sideCoeff i j v r k h*
          StaticD03.Chart.gaussian (sidePowers i j w q k h) (sidePowers i j v r k h)) *
            StaticD04.mass (outsidePowers i j w) else 0 := by
    rw [side_value_bracket hne]
    split_ifs at * <;> simp_all
    <;> ring
  have hsum2 : (∑ b : Pattern s,if b i=false ∧ b j=false then
      (Sector.guidingBracket (sideValue i j w b q k h)
        (sideValue i j v b r k h)).re else 0) =
      ∑ b : Pattern s,if b i=false ∧ b j=false ∧ outsidePattern i j w b ∧
        outsidePattern i j v b ∧ outsidePowers i j w=outsidePowers i j v then
        (2*sideCoeff i j w q k h*sideCoeff i j v r k h*
          StaticD03.Chart.gaussian (sidePowers i j w q k h) (sidePowers i j v r k h))*
          StaticD04.mass (outsidePowers i j w) else 0 :=
    Finset.sum_congr rfl fun b _=>hp b
  rw [hsum2]
  rw [spectator_pattern_sum i j w v e rfl rfl]
  simp only [sideCoeff,sidePowers,overlap_zero,extract,i,j]
  ring

end
end FQHEResearch.StaticD05.ChartBinding
