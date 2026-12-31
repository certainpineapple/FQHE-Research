import FQHEResearch.StaticD04TKFiveFullLower
import FQHEResearch.StaticD04TKTripleOrbitBound

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem tk_triple_lower_normalized_scalar {t A q b : ℝ}
    (hA : 0≤A) (ht : t≤45) (hq : 0≤q)
    (hb : b≤10*(1+A)) (H : 10*t-90*A≤b*q) :
    t-180*A≤q := by
  have J:=mul_le_mul_of_nonneg_right hb hq
  have K:=mul_le_mul_of_nonneg_right (show 1+A≤(1+A)^2 by nlinarith) hq
  have H' : t-2*45*A≤(1+A)^2*q := by nlinarith only [hA,H.trans J,K]
  simpa only [show (4:ℝ)*45=180 by norm_num] using estimate_lower hA (by norm_num) ht H'

theorem tk_triple_average_lower_of_orbit_bound {p n : ℕ} {t A : ℝ}
    (hA : 0≤A) (ht : t≤45)
    (hne : fivePacketOrbit (p-1) n≠0)
    (hb : ‖fivePacketOrbit (p-1) n‖^2≤10*(1+A))
    (hOrbit : ∀ T∈fiveBucket 3,∀ Y∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      10*t-90*A≤restricted p T Y) :
    t-180*A≤fiveElimAverage p (n+4*(p-1)) (fivePhysicalTrial p n) 3 := by
  have hl (T : Labels 5) (hT : T∈fiveBucket 3) :
      t-180*A≤eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) T := by
    apply le_minimum ⟨_,lowest_mem (five_trial_relative p n)⟩
    intro F hF
    have H:=hOrbit T hT _ (normalized_trial_lift_to_orbit hne hF)
    rw [restricted_all_orbit_scale] at H
    exact tk_triple_lower_normalized_scalar hA ht (restricted_nonneg p T F) hb H
  have H:=Finset.sum_le_sum hl
  rw [Finset.sum_const,five_bucket_cards.1,nsmul_eq_mul] at H
  rw [fiveElimAverage,fiveElimSum,five_bucket_cards.1]
  change t-180*A≤(∑ T∈fiveBucket 3,eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) T)/(10:ℝ)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
  rw [mul_comm]
  exact H

theorem tk_triple_average_lower {n : ℕ} (hn : 9≤n)
    (ha : a (2/3:ℝ) 9 10 n≤1/2) :
    (1/10:ℝ)*actualNorthEnergy 2-180*a (2/3:ℝ) 9 10 n≤
      fiveElimAverage 2 (n+4) (fivePhysicalTrial 2 n) 3 := by
  let t := (1/10:ℝ)*actualNorthEnergy 2
  let A := a (2/3:ℝ) 9 10 n
  have ha0 : 0≤A := a_nonneg (by norm_num)
  have hnorm := abs_le.mp (five_packet_tk_gram hn)
  have hx : fivePacketOrbit 1 n≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2≠0)] at hnorm
    linarith [hnorm.1]
  have ht : t≤45 := by
    let r : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
    have H:=(tk_local_minimum_bounds r).2.2.2
    dsimp [t]
    linarith
  have hb : ‖fivePacketOrbit 1 n‖^2≤10*(1+A) := by linarith [hnorm.2]
  have hP : fiveBucket 3=fivePartitions := by
    ext T
    simp [fiveBucket,subsets,fivePartitions] <;> omega
  apply tk_triple_average_lower_of_orbit_bound (p:=2) ha0 ht hx hb
  intro T hT Y hY
  rw [hP] at hT
  have H:=tk_triple_orbit_bound hn T hT hY
  change 10*t-90*A≤_
  dsimp only [t,A]
  linarith only [H]

end
end FQHEResearch.StaticD05
