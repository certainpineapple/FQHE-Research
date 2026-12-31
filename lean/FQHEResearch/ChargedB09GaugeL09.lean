import FQHEResearch.ChargedB09GaugeCore
namespace FQHEResearch.ChargedB09
set_option maxRecDepth 4096 in
theorem gauge_checked09 : gaugeCheck 9 = true := by decide +kernel
end FQHEResearch.ChargedB09
