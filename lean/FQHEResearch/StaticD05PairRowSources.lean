import FQHEResearch.StaticD05PairChartCommon
import FQHEResearch.StaticD05PairSeriesReadout

/-! Four exact physical row sources, before evaluating the centre.
The mixed derivative identity separates relative and centre motion. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ} (i j : Fin s) (F : Wave s) (b : Pattern s)

def pairDouble : P s := F (setPair i j b true true)

def pairPlus : P s :=
  F (setPair i j b false true)+F (setPair i j b true false)

def pairMix : P s :=
  F (setPair i j b false true)-F (setPair i j b true false)

def pairAnti : P s := pairMix i j F b + pairDiff i j (pairDouble i j F b)

def pairGround : P s := F (setPair i j b false false) -
  C (1/2:ℂ)*pairDiff i j (pairMix i j F b) -
  C (1/4:ℂ)*pairDiff i j (pairDiff i j (pairDouble i j F b))

theorem pair_bar_sum :
    leftBar i j F b+rightBar i j F b =
      pairPlus i j F b-pairCommon i j (pairDouble i j F b) := by
  simp only [leftBar,rightBar,pairPlus,pairDouble,pair_common_apply]
  ring

theorem pair_bar_diff :
    rightBar i j F b-leftBar i j F b = pairAnti i j F b := by
  simp only [rightBar,leftBar,pairAnti,pairMix,pairDouble,pair_diff_apply]
  ring

theorem pair_center_constant :
    regular i j F b = pairGround i j F b -
      C (1/2:ℂ)*pairCommon i j (pairPlus i j F b) +
      C (1/4:ℂ)*pairCommon i j (pairCommon i j (pairDouble i j F b)) := by
  simp only [regular,pairGround,pairMix,pairPlus,pairDouble,pair_common_apply,pair_diff_apply,
    map_add,map_sub,commute_deriv i j]
  have h : (2 : P s)*C (1/2:ℂ)=1 := by
    rw [← map_ofNat (C : ℂ →+* P s) 2,← map_mul]
    norm_num
  have k : (4 : P s)*C (1/4:ℂ)=1 := by
    rw [← map_ofNat (C : ℂ →+* P s) 4,← map_mul]
    norm_num
  linear_combination
    (pderiv i (F (setPair i j b true false)) + pderiv j (F (setPair i j b false true)))*h -
    pderiv j (pderiv i (F (setPair i j b true true)))*k

theorem pair_derive_common (p : ℕ) (f : P s) :
    pairJetDerive p i j (pairCommon i j f) = pairCommon i j (pairJetDerive p i j f) := by
  unfold pairJetDerive
  split_ifs
  · rfl
  simp only [pair_diff_apply,pair_common_apply,map_add,map_sub,commute_deriv i j]
  ring

end
end FQHEResearch.StaticD05
