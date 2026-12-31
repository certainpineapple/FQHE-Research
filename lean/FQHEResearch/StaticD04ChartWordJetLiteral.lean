import FQHEResearch.StaticD04ChartWordHolCoeff

/-! The original chart sums the four local orbital sides. The
literal D05 series is the same sum for every independent xi-bar
coefficient (including h>2, identically zero). -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane MvPolynomial
open StaticD03.Chart
noncomputable section
variable {s : ℕ}

def holSide (u : StaticD03.Chart.Pair) (q : Side) (k : ℕ) (z : ℂ) : ℂ :=
  (StaticD03.Chart.c u.1 q.1 * StaticD03.Chart.c u.2 q.2 *
      signs (top u.1 q.1) (top u.2 q.2) k : ℝ) *
    z^(top u.1 q.1+top u.2 q.2-k)

theorem chart_jet_reindex (i j : Fin s) (w : Word s) (b : Pattern s)
    (z : Fin s → ℂ) (k h : ℕ) :
    chartWordJet i j w b z k h =
      (∑ q : Side, holSide (w i,w j) q k (z i) *
          (signs (digit q.1) (digit q.2) h:ℂ) *
          star (z i)^(digit q.1+digit q.2-h)) *
        spectatorValue i j w b z := by
  unfold chartWordJet
  congr 1
  symm
  refine Fintype.sum_equiv (swapSides (w i,w j)) _ _ fun q=>?_
  simp only [swapSides,Equiv.coe_fn_mk,localSideAmplitude,holSide,scale,planeJet,
    StaticD03.Chart.monomial,exponent,top,c,side_bar,digit,Nat.sub_zero,Nat.add_zero]
  push_cast
  ring

private theorem anti_side_cases (d : ℂ) (a b : ℕ) (h : ℕ)
    (ha : a≤1) (hb : b≤1) :
    (signs a b h:ℂ)*d^(a+b-h) =
      if h=0 then d^(a+b)
      else if h=1 then (if a=0 ∧ b=1 then 1 else if a=1 ∧ b=0 then -1 else 0)
      else if h=2 then (if a=1 ∧ b=1 then -1 else 0)
      else 0 := by
  by_cases hh : h>2
  · rw [signs_above (by omega)]
    simp [show h≠0 by omega,show h≠1 by omega,show h≠2 by omega]
  interval_cases a <;> interval_cases b <;> interval_cases h <;>
    norm_num [signs,Finset.sum_range_succ]

theorem chart_word_jet_literal {i j : Fin s} (hne : i≠j)
    (w : Word s) (b : Pattern s) (z : Fin s → ℂ) (k h : ℕ) :
    ((series i j (guidingWord w) b z).coeff k).coeff h =
      chartWordJet i j w b z k h := by
  rw [pair_series_all_coeff,chart_jet_reindex]
  dsimp only
  have hq (a c' : Bool) :=
    pair_word_hol_coeff hne w b z k a c'
  have H00 := hq false false
  have H10 := hq true false
  have H01 := hq false true
  have H11 := hq true true
  simp only at H00 H10 H01 H11
  rw [H00,H10,H01,H11]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  -- Rewrite each complete side amplitude, retaining the original four terms.
  have H (a c' : Bool) :
      holSide (w i,w j) (a,c') k (z i) *
        (signs (digit a) (digit c') h:ℂ) *
        star (z i)^(digit a+digit c'-h) =
      holSide (w i,w j) (a,c') k (z i) *
        (if h=0 then star (z i)^(digit a+digit c')
         else if h=1 then (if digit a=0 ∧ digit c'=1 then 1 else if digit a=1 ∧ digit c'=0 then -1 else 0)
         else if h=2 then (if digit a=1 ∧ digit c'=1 then -1 else 0) else 0) := by
    rw [mul_assoc,anti_side_cases _ _ _ _ (by cases a <;> decide) (by cases c' <;> decide)]
  simp only [H]
  norm_num [digit]
  by_cases h0 : h=0
  · simp [h0,holSide]
    <;> ring
  by_cases h1 : h=1
  · simp [h0,h1,holSide]
    <;> ring
  by_cases h2 : h=2
  · simp [h0,h1,h2,holSide]
    <;> ring
  simp [h0,h1,h2]

end
end FQHEResearch.StaticD05.ChartBinding
