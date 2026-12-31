import FQHEResearch.ChargedB09GaugeCore
namespace FQHEResearch.ChargedB09
set_option maxRecDepth 4096 in
theorem gauge_checked05 : gaugeCheck 5 = true := by decide +kernel
end FQHEResearch.ChargedB09
