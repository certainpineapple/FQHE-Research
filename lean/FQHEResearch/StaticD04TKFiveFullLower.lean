import FQHEResearch.StaticD04TKFiveSharpGram
import FQHEResearch.StaticD04FiveExactMinGap
import FQHEResearch.StaticD07Errors
import FQHEResearch.StaticD04TKPartitionTailLower
import FQHEResearch.StaticD04TKFullOrbitSum

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem tk_full_energy_bound : actualNorthEnergy 2+Chart.deltaP 1≤45 := by
  let r : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  calc
    _=minimum (jointActualEnergy 2 r) (actualJointFixed 2 r (jointLocalInput 2 r)):=
      ChartBinding.exact_five_local_minimum_gap 1 r
    _≤_ := (tk_local_minimum_bounds r).2.1

theorem tk_full_lower_normalized_scalar {E A q b : ℝ}
    (hA : 0≤A) (hE : E≤45) (hq : 0≤q)
    (hb : b≤10*(1+A))
    (H : 10*(E-90*A)≤(1+A)*(b*q)) : E-180*A≤q := by
  have J:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hq)
    (show 0≤1+A by linarith)
  have h : E-2*45*A≤(1+A)^2*q := by nlinarith only [H.trans J]
  simpa only [show (4:ℝ)*45=180 by norm_num] using estimate_lower hA (by norm_num) hE h

theorem tk_full_average_lower_of_orbit_bound {p n : ℕ} {E A : ℝ}
    (hA : 0≤A) (hE : E≤45)
    (hne : fivePacketOrbit (p-1) n≠0)
    (hb : ‖fivePacketOrbit (p-1) n‖^2≤10*(1+A))
    (hOrbit : ∀ Y∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      10*(E-90*A)≤(1+A)*restricted p Finset.univ Y) :
    E-180*A≤fiveElimAverage p (n+4*(p-1)) (fivePhysicalTrial p n) 5 := by
  rw [five_full_average]
  apply le_minimum ⟨_,lowest_mem (five_trial_relative p n)⟩
  intro F hF
  have H:=hOrbit _ (normalized_trial_lift_to_orbit hne hF)
  rw [restricted_all_orbit_scale] at H
  exact tk_full_lower_normalized_scalar hA hE (restricted_nonneg p (Finset.univ : Labels 5) F) hb H

theorem tk_full_average_lower {n : ℕ} (hn : 9≤n)
    (ha : a (2/3:ℝ) 9 10 n≤1/2) :
    actualNorthEnergy 2+Chart.deltaP 1-180*a (2/3:ℝ) 9 10 n≤
      fiveElimAverage 2 (n+4) (fivePhysicalTrial 2 n) 5 := by
  have ha0 : 0≤a (2/3:ℝ) 9 10 n := a_nonneg (by norm_num)
  have hnorm := abs_le.mp (five_packet_tk_gram hn)
  have hx : fivePacketOrbit 1 n≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2≠0)] at hnorm
    linarith [hnorm.1]
  have hb : ‖fivePacketOrbit 1 n‖^2≤10*(1+a (2/3:ℝ) 9 10 n) := by linarith [hnorm.2]
  exact tk_full_average_lower_of_orbit_bound (p:=2) ha0 tk_full_energy_bound hx hb
    (fun Y hY=>tk_full_orbit_sum_bound hn hY)

end
end FQHEResearch.StaticD05
