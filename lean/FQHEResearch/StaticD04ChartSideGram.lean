import FQHEResearch.StaticD04ChartSpectatorBinding
import FQHEResearch.StaticD04ChartWordJetLiteral

/-! Exact two-side mixed integrals within a fixed spectator LL
pattern. Each side is a single mixed center monomial times one
spectator monomial; the D03 entry is their Gaussian Gram matrix. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial MeasureTheory
open StaticD03.Chart
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

def sidePowers (i j : Fin s) (w : Word s) (q : Side) (k h : ℕ) : Powers :=
  StaticD03.Chart.exponent (StaticD03.Chart.monomial (w i,w j) q) k h 0 0

def sideCoeff (i j : Fin s) (w : Word s) (q : Side) (k h : ℕ) : ℝ :=
  scale (w i,w j) q 0 * planeJet (StaticD03.Chart.monomial (w i,w j) q) k h

def sideValue (i j : Fin s) (w : Word s) (b : Pattern s)
    (q : Side) (k h : ℕ) : Sector.GuidingValue s :=
  fun u=>localSideAmplitude (w i,w j) q k h (gaussian i u i) *
    spectatorValue i j w b (gaussian i u)

theorem side_value_eq {i j : Fin s} (hne : i≠j) (w : Word s)
    (b : Pattern s) (q : Side) (k h : ℕ) :
    sideValue i j w b q k h =
      if outsidePattern i j w b then
        (sideCoeff i j w q k h:ℂ) •
          Sector.chartCenterValue i (sidePowers i j w q k h)
            (MvPolynomial.monomial (outsidePowers i j w) 1)
      else 0 := by
  classical
  by_cases hb : outsidePattern i j w b
  · rw [if_pos hb]
    funext u
    unfold sideValue
    rw [spectator_eval hne,if_pos hb]
    simp [localSideAmplitude,sideCoeff,sidePowers,Sector.chartCenterValue]
    <;> ring
  · rw [if_neg hb]
    funext u
    unfold sideValue
    rw [spectator_eval hne,if_neg hb,mul_zero]
    rfl

private theorem bracket_scale_left (F G : Sector.GuidingValue s) (c : ℂ) :
    Sector.guidingBracket (c • F) G=star c*Sector.guidingBracket F G := by
  simp only [Sector.guidingBracket,Pi.smul_apply,smul_eq_mul,star_mul']
  simp only [mul_assoc,mul_left_comm (star _) (star c),integral_const_mul]

theorem side_value_bracket {i j : Fin s} (hne : i≠j) (w v : Word s)
    (b : Pattern s) (q r : Side) (k h : ℕ) :
    Sector.guidingBracket (sideValue i j w b q k h) (sideValue i j v b r k h) =
      if outsidePattern i j w b ∧ outsidePattern i j v b ∧
          outsidePowers i j w=outsidePowers i j v then
        (2:ℂ)*(sideCoeff i j w q k h*sideCoeff i j v r k h*
          StaticD03.Chart.gaussian (sidePowers i j w q k h) (sidePowers i j v r k h) *
          StaticD04.mass (outsidePowers i j w):ℝ)
      else 0 := by
  classical
  rw [side_value_eq hne,side_value_eq hne]
  by_cases hw : outsidePattern i j w b
  · by_cases hv : outsidePattern i j v b
    · rw [if_pos hw,if_pos hv,bracket_scale_left,Sector.guiding_bracket_scale,
        Sector.chart_center_spectator_moment _ _ _ _ _ (by simp) (by simp)]
      by_cases hm : outsidePowers i j w=outsidePowers i j v
      · simp [hw,hv,hm,Complex.star_def]
        <;> ring
      · simp [hw,hv,hm]
    · simp [hw,hv,Sector.guidingBracket]
  · simp [hw,Sector.guidingBracket]

end
end FQHEResearch.StaticD05.ChartBinding
