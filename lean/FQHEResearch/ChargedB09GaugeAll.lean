import FQHEResearch.ChargedB09GaugeL00
import FQHEResearch.ChargedB09GaugeL01
import FQHEResearch.ChargedB09GaugeL02
import FQHEResearch.ChargedB09GaugeL03
import FQHEResearch.ChargedB09GaugeL04
import FQHEResearch.ChargedB09GaugeL05
import FQHEResearch.ChargedB09GaugeL06
import FQHEResearch.ChargedB09GaugeL07
import FQHEResearch.ChargedB09GaugeL08
import FQHEResearch.ChargedB09GaugeL09
import FQHEResearch.ChargedB09GaugeL10
import FQHEResearch.ChargedB09GaugeL11
import FQHEResearch.ChargedB09GaugeL12
import FQHEResearch.ChargedB09GaugeL13
import FQHEResearch.ChargedB09GaugeL14
namespace FQHEResearch.ChargedB09
theorem gauge_checked (l : ℕ) (hl : l ≤ 14) : gaugeCheck l = true := by
  have he : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gauge_checked00
  · exact gauge_checked01
  · exact gauge_checked02
  · exact gauge_checked03
  · exact gauge_checked04
  · exact gauge_checked05
  · exact gauge_checked06
  · exact gauge_checked07
  · exact gauge_checked08
  · exact gauge_checked09
  · exact gauge_checked10
  · exact gauge_checked11
  · exact gauge_checked12
  · exact gauge_checked13
  · exact gauge_checked14
end FQHEResearch.ChargedB09
