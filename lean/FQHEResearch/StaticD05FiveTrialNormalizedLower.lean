import FQHEResearch.StaticD05FiveOrbitTripleLower
import FQHEResearch.StaticD05FiveTrialLiftLimit
import FQHEResearch.StaticD05FiveSignedAverages

/-! Restore the exact physical normalization before taking the
infimum over all lifts. The factor tends to 10, giving E5≥eA+γ
and E3≥eA/10 in the eventual lower-bound sense. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem normalized_trial_lift_to_orbit {p n : ℕ}
    (hne : fivePacketOrbit (p-1) n≠0) {F : Wave 5}
    (hF : F∈Lifts (n+4*(p-1)) (fivePhysicalTrial p n)) :
    (‖fivePacketOrbit (p-1) n‖:ℂ) • F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n) := by
  let c : ℂ := (‖fivePacketOrbit (p-1) n‖:ℝ)
  have hc : ‖fivePacketOrbit (p-1) n‖≠0 := norm_ne_zero_iff.mpr hne
  have he : C c * fivePhysicalTrial p n=fivePacketOrbit (p-1) n := by
    unfold fivePhysicalTrial
    rw [← mul_assoc,← map_mul]
    have h : c*((‖fivePacketOrbit (p-1) n‖⁻¹:ℝ):ℂ)=1 := by
      dsimp [c]
      rw [← Complex.ofReal_mul,mul_inv_cancel₀ hc,Complex.ofReal_one]
    rw [h,map_one,one_mul]
  have H := scalar_lifts c hF
  rw [he] at H
  have hw : factorWave (C c) F=c • F := by
    funext b
    simp only [factorWave,Pi.smul_apply,C_mul']
  rwa [hw] at H

theorem restricted_orbit_scale {p : ℕ} (hp : p=1 ∨ p=2)
    (I : Labels 5) (n : ℕ) (F : Wave 5) :
    restricted p I ((‖fivePacketOrbit (p-1) n‖:ℂ) • F)=
      ‖fivePacketOrbit (p-1) n‖^2*restricted p I F := by
  unfold restricted
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i<j
  · simp only [if_pos hij,actual_contact_smul hp hij.ne,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · simp [hij]

theorem five_eta_limit (D : ℕ) : Tendsto (fun n : ℕ=>eta (2/3:ℝ) D n) atTop (𝓝 0) := by
  obtain ⟨m,hm,hr⟩ := ((eventually_ge_atTop D).and
    ((etaRatio_limit (2/3:ℝ) D).eventually_lt_const
      (by norm_num : (2/3:ℝ)<1))).exists
  exact (eta_tail (by norm_num : (0:ℝ)≤2/3) hm hr).2

theorem five_full_average_lower {p : ℕ} (hp : p=1 ∨ p=2)
    {γ : ℝ} (hg : ∀ A (hA : A∈fivePartitions),
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      actualNorthEnergy p+γ≤minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, actualNorthEnergy p+γ-ε≤
      fiveElimAverage p (n+4*(p-1)) (fivePhysicalTrial p n) 5 := by
  let t := actualNorthEnergy p+γ-ε
  let c : ℕ→ℝ := fun n=>(1+10*eta (2/3:ℝ) (4*(p-1)+5+2) n)*‖fivePacketOrbit (p-1) n‖^2
  have hct : Tendsto c atTop (𝓝 10) := by
    have H := ((tendsto_const_nhds (x:=(1:ℝ))).add ((five_eta_limit (4*(p-1)+5+2)).const_mul 10)).mul
      (five_orbit_norm_sq_limit (p-1))
    simpa [c] using H
  have ht : ∀ᶠ n : ℕ in atTop,c n*t<10*(actualNorthEnergy p+γ-ε/2) :=
    (hct.mul_const t).eventually_lt_const (by dsimp [t]; linarith)
  filter_upwards [five_orbit_full_lift_lower hp hg (half_pos hε),
    five_eta_small_eventually (p-1),ht] with n hn hsmall hb
  rw [five_full_average]
  apply le_minimum ⟨lowest _,lowest_mem (five_trial_relative p n)⟩
  intro F hF
  have hne := five_packet_orbit_nonzero hsmall.1 hsmall.2
  have H := hn _ (normalized_trial_lift_to_orbit hne hF)
  rw [restricted_orbit_scale hp] at H
  have H' : 10*(actualNorthEnergy p+γ-ε/2)≤c n*restricted p Finset.univ F := by
    simpa only [c,mul_assoc] using H
  have hc : 0<c n := by
    dsimp [c]
    have hη : 0≤eta (2/3:ℝ) (4*(p-1)+5+2) n := eta_nonneg (by norm_num)
    exact mul_pos (by linarith) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
  exact (mul_le_mul_left hc).mp (le_of_lt (hb.trans_le H'))

theorem five_triple_average_lower {p : ℕ} (hp : p=1 ∨ p=2)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (1/10:ℝ)*actualNorthEnergy p-ε≤
      fiveElimAverage p (n+4*(p-1)) (fivePhysicalTrial p n) 3 := by
  let t := (1/10:ℝ)*actualNorthEnergy p-ε
  have ht : ∀ᶠ n : ℕ in atTop,‖fivePacketOrbit (p-1) n‖^2*t<actualNorthEnergy p-5*ε :=
    ((five_orbit_norm_sq_limit (p-1)).mul_const t).eventually_lt_const (by dsimp [t]; linarith)
  have hP : fiveBucket 3=fivePartitions := by
    ext A
    simp [fiveBucket,subsets,fivePartitions] <;> omega
  have hAll : ∀ᶠ n : ℕ in atTop,∀ A∈fivePartitions,
      ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      actualNorthEnergy p-5*ε≤restricted p A F := by
    apply (eventually_all_finset _).mpr
    intro A hA
    exact five_orbit_triple_lift_lower hp A hA (by positivity)
  filter_upwards [hAll,five_eta_small_eventually (p-1),ht] with n hn hsmall hb
  have hl (A : Labels 5) (hA : A∈fiveBucket 3) :
      t≤eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) A := by
    rw [hP] at hA
    apply le_minimum ⟨lowest _,lowest_mem (five_trial_relative p n)⟩
    intro F hF
    have hne := five_packet_orbit_nonzero hsmall.1 hsmall.2
    have H := hn A hA _ (normalized_trial_lift_to_orbit hne hF)
    rw [restricted_orbit_scale hp] at H
    exact (mul_le_mul_left (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))).mp (le_of_lt (hb.trans_le H))
  have H := Finset.sum_le_sum hl
  rw [Finset.sum_const,five_bucket_cards.1,nsmul_eq_mul] at H
  rw [fiveElimAverage,fiveElimSum,five_bucket_cards.1]
  change t≤(∑ I∈fiveBucket 3,eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I)/(10:ℝ)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
  rw [mul_comm t]
  exact H

end
end FQHEResearch.StaticD05
