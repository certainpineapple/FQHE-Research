import FQHEResearch.StaticD04TKFiveFourUpper
import FQHEResearch.StaticD04TK200Margin
import FQHEResearch.StaticD04AllPWidthBounded
import FQHEResearch.StaticD04FiveAllDegreeNull
import FQHEResearch.StaticD03TKMatch
import FQHEResearch.StaticD04PhysicalChartDifference

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Chart StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section

theorem tk_general_delta_fraction : Chart.deltaP 1=(tkGapQ:ℝ) := by
  let r : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  have h := exact_physical_five_delta 1 r
  have hT := exact_physical_five_delta_of_sectors 1 TK.A TK.B r
  rw [← h,hT,TK.exact_difference]
  norm_num [tkGapQ]

end
end FQHEResearch.StaticD05.ChartBinding

namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open scoped StaticD04
noncomputable section

theorem tk_trial_unit_at_gate {n : ℕ} (hn : 9≤n)
    (ha : a (2/3:ℝ) 9 10 n≤1/2) : fivePhysicalTrial 2 n∈units 5 2 (n+4) := by
  have hnorm := (abs_le.mp (five_packet_tk_gram hn)).1
  have hne : fivePacketOrbit 1 n≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2≠0)] at hnorm
    linarith
  have hunit : ‖fivePhysicalTrial 2 n‖=1 := by
    unfold fivePhysicalTrial
    change ‖C ((‖fivePacketOrbit 1 n‖⁻¹:ℝ):ℂ)*fivePacketOrbit 1 n‖=1
    rw [C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  rw [units_eq]
  exact ⟨five_trial_relative 2 n,five_trial_physical 2 n,hunit⟩

theorem tk_width_200_original {M : ℕ} (hM : 200≤M) : (5787/100000:ℝ)<width 5 2 M := by
  let n := M-4
  let A := a (2/3:ℝ) 9 10 n
  let Y := y (7/12:ℝ) 9 4 10 n
  let E := error 45 4 A Y
  have hn : 9≤n := by dsimp [n]; omega
  have hgate := tk_gate_196_L4.tail (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (show 196≤n by dsimp [n]; omega)
  have ha : A≤1/2 := hgate.small
  have h0 : 0≤A := a_nonneg (by norm_num)
  have hy : 0≤Y := y_nonneg (by norm_num)
  have hE : 180*A≤E := by
    unfold E error
    have H : 0≤2*(4:ℝ)*(2*Real.sqrt (2*Y)+Y) := by positivity
    linarith
  have hE0 : 0≤E := (show 0≤180*A by positivity).trans hE
  have hmargin : 26*E<(tkGapQ:ℝ)-5787/100000 := by
    have H:=tk_error_L4 hM
    change error 1170 4 A Y<(tkGapQ:ℝ)-5787/100000 at H
    unfold E error at *
    nlinarith
  have h5 := tk_full_average_lower hn ha
  have h3 := tk_triple_average_lower hn ha
  have h4 := tk_four_average_upper hn ha
  have H : Chart.deltaP 1-16*E≤connected 2 (n+4) (fivePhysicalTrial 2 n) := by
    rw [connected_five_averages (Or.inr rfl) (five_trial_relative 2 n) (five_trial_physical 2 n)]
    change actualNorthEnergy 2+Chart.deltaP 1-180*A≤_ at h5
    change (1/10:ℝ)*actualNorthEnergy 2-180*A≤_ at h3
    change _≤(2/5:ℝ)*actualNorthEnergy 2+E at h4
    linarith
  rw [ChartBinding.tk_general_delta_fraction] at H
  have hp : (5787/100000:ℝ)<connected 2 (n+4) (fivePhysicalTrial 2 n) := by linarith
  obtain ⟨z,hz,hzero⟩ := delta5_all_large_null (p:=2) (M:=M) (by norm_num) (by omega)
  have hdeg : n+4=M := by dsimp [n]; omega
  have hx := tk_trial_unit_at_gate hn ha
  rw [hdeg] at hx hp
  have hw := all_width_ge_difference hx hz
  rw [hzero,sub_zero] at hw
  exact hp.trans_le hw

end
end FQHEResearch.StaticD05.Sector
