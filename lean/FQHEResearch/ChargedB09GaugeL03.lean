import FQHEResearch.ChargedB09GaugeCore
namespace FQHEResearch.ChargedB09
set_option maxRecDepth 4096 in
theorem gauge_checked03 : gaugeCheck 3 = true := by decide +kernel
end FQHEResearch.ChargedB09
