import FQHEResearch.StaticD04TKOrbitRestrictedUpper
import FQHEResearch.StaticD04TKFiveTripleLower
import FQHEResearch.StaticD07Errors

namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section

theorem tk_trial_restricted_scale (I : Labels 5) (n : ℕ) (G : Labels 5→Wave 5) :
    restricted 2 I (fiveTrialLift 2 n G)=
      (‖fivePacketOrbit 1 n‖^2)⁻¹*restricted 2 I (fiveLiftOrbit 1 n G) := by
  unfold restricted
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  by_cases h : i<j
  · simp only [if_pos h]
    exact five_trial_contact_scale (Or.inr rfl) h.ne G n
  · simp [h]

theorem tk_four_eliminated_upper {I : Labels 5} (hI : I.card=4) {n : ℕ}
    (hn : 9≤n) (ha : a (2/3:ℝ) 9 10 n≤1/2) :
    eliminated 2 (n+4) (fivePhysicalTrial 2 n) I≤
      (2/5:ℝ)*actualNorthEnergy 2+
        error 45 4 (a (2/3:ℝ) 9 10 n) (y (7/12:ℝ) 9 4 10 n) := by
  classical
  let A := a (2/3:ℝ) 9 10 n
  let Y := y (7/12:ℝ) 9 4 10 n
  let e := (2/5:ℝ)*actualNorthEnergy 2
  let Q := (Real.sqrt ((1+A)*e)+Real.sqrt (45*Y)*2)^2
  have h0 : 0≤A := a_nonneg (by norm_num)
  have hY : 0≤Y := y_nonneg (by norm_num)
  have hNorth := (tk_local_minimum_bounds (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5)).2.2
  have he : 0≤e := by unfold e; linarith [hNorth.1]
  have he45 : e≤45 := by unfold e; linarith [hNorth.2]
  have hf (B : Labels 5) (hB : B∈fivePartitions) :=
    tk_four_subset_fixed_lift (Finset.mem_filter.mp hB).2 hI
  let G : Labels 5→Wave 5 := fun B=>if h : B∈fivePartitions then Classical.choose (hf B h) else 0
  have hG (B : Labels 5) (hB : B∈fivePartitions) : G B∈Lifts 4 (fiveLocalInput B 1) := by
    simp only [G,dif_pos hB]
    exact (Classical.choose_spec (hf B hB)).1
  have hV (B : Labels 5) (hB : B∈fivePartitions) : ∀ b,lower (fiveAxis B) (G B b)=0 := by
    simp only [G,dif_pos hB]
    exact (Classical.choose_spec (hf B hB)).2.1
  have hE (B : Labels 5) (hB : B∈fivePartitions) :
      fiveRestrictedInternal 2 B I (G B) ≤ (if B⊆I then actualNorthEnergy 2 else 0) := by
    simp only [G,dif_pos hB]
    exact (Classical.choose_spec (hf B hB)).2.2.1
  have hR (B : Labels 5) (hB : B∈fivePartitions) : waveFischerMass (G B)≤4 := by
    simp only [G,dif_pos hB]
    exact (Classical.choose_spec (hf B hB)).2.2.2
  let F := fiveTrialLift 2 n G
  have hF : F∈Lifts (n+4) (fivePhysicalTrial 2 n) := five_trial_lift_mem 2 n G hG
  have hmin := minimum_le (fun W _=>restricted_nonneg 2 I W) hF
  have hbound := tk_orbit_restricted_upper hI hn G hG hV hR hE
  change restricted 2 I (fiveLiftOrbit 1 n G)≤10*Q at hbound
  have hnorm := (abs_le.mp (five_packet_tk_gram hn)).1
  have hN : 10*(1-A)≤‖fivePacketOrbit 1 n‖^2 := by linarith
  have hpos : 0<‖fivePacketOrbit 1 n‖^2 := by linarith
  have hscale : ‖fivePacketOrbit 1 n‖^2*restricted 2 I F=
      restricted 2 I (fiveLiftOrbit 1 n G) := by
    dsimp [F]
    rw [tk_trial_restricted_scale,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
  have H : (1-A)*restricted 2 I F≤Q := by
    have H' := (mul_le_mul_of_nonneg_right hN (restricted_nonneg 2 I F)).trans_eq hscale
    nlinarith [H'.trans hbound]
  have hu := estimate_upper (R:=2) he he45 h0 ha hY (by norm_num) H
  exact hmin.trans (by simpa [Q,show (2:ℝ)^2=4 by norm_num] using hu)

theorem tk_four_average_upper {n : ℕ} (hn : 9≤n)
    (ha : a (2/3:ℝ) 9 10 n≤1/2) :
    fiveElimAverage 2 (n+4) (fivePhysicalTrial 2 n) 4≤
      (2/5:ℝ)*actualNorthEnergy 2+
        error 45 4 (a (2/3:ℝ) 9 10 n) (y (7/12:ℝ) 9 4 10 n) := by
  have hs := Finset.sum_le_sum (s:=fiveBucket 4) (fun I hI=>
    tk_four_eliminated_upper ((Finset.mem_filter.mp hI).2) hn ha)
  rw [Finset.sum_const,five_bucket_cards.2.1,nsmul_eq_mul] at hs
  rw [fiveElimAverage,fiveElimSum,five_bucket_cards.2.1]
  linarith

end
end FQHEResearch.StaticD05.Sector
