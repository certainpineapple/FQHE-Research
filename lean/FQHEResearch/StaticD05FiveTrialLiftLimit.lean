import FQHEResearch.StaticD05FiveCommonLiftEdgeLimit
import FQHEResearch.StaticD05FivePacketGram

/-! Exact normalization of the one common lift. In particular the
factor is 1/10 in the limiting energy, not a triangle estimate. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter Topology
open scoped StaticD04
noncomputable section

theorem five_orbit_norm_sq_limit (l : ℕ) :
    Tendsto (fun n : ℕ => ‖fivePacketOrbit l n‖^2) atTop (𝓝 10) := by
  obtain ⟨m,hm,hr⟩ := ((eventually_ge_atTop (4*l)).and
    ((etaRatio_limit (2/3:ℝ) (4*l)).eventually_lt_const
      (by norm_num : (2/3:ℝ)<1))).exists
  have hη := (eta_tail (by norm_num : (0:ℝ)≤2/3) hm hr).2.const_mul (100:ℝ)
  have hLo := (tendsto_const_nhds (x := (10:ℝ))).sub hη
  have hHi := (tendsto_const_nhds (x := (10:ℝ))).add hη
  rw [mul_zero,sub_zero] at hLo
  rw [mul_zero,add_zero] at hHi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
  · filter_upwards [eventually_ge_atTop (4*l)] with n hn
    have h := (abs_le.mp (five_packet_orbit_gram hn)).1
    linarith
  · filter_upwards [eventually_ge_atTop (4*l)] with n hn
    have h := (abs_le.mp (five_packet_orbit_gram hn)).2
    linarith

theorem five_trial_contact_scale {p : ℕ} {i j : Fin 5} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (G : Finset (Fin 5) → Wave 5) (n : ℕ) :
    contact i j p (fiveTrialLift p n G) =
      (‖fivePacketOrbit (p-1) n‖^2)⁻¹ * contact i j p (fiveLiftOrbit (p-1) n G) := by
  have h : fiveTrialLift p n G =
      ((‖fivePacketOrbit (p-1) n‖⁻¹ : ℝ):ℂ) • fiveLiftOrbit (p-1) n G := by
    funext b
    simp only [fiveTrialLift,factorWave,Pi.smul_apply,C_mul']
  rw [h,actual_contact_smul hp hne,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow]

theorem five_trial_lift_edge_limit {p : ℕ} {i j : Fin 5}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0) :
    Tendsto (fun n : ℕ => contact i j p (fiveTrialLift p n G)) atTop
      (𝓝 ((1/10:ℝ)*∑ A ∈ fivePartitions, if i∈A ↔ j∈A then contact i j p (G A) else 0)) := by
  have hN := (five_orbit_norm_sq_limit (p-1)).inv₀ (by norm_num : (10:ℝ)≠0)
  have hE := five_common_lift_edge_limit hp hne G hG hV
  have ht := hN.mul hE
  rw [show (10:ℝ)⁻¹ = 1/10 by norm_num] at ht
  apply ht.congr
  intro n
  exact (five_trial_contact_scale hp hne G n).symm

end
end FQHEResearch.StaticD05
