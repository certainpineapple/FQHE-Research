import FQHEResearch.StaticD04FiveAllLiftEdgeLimit
import FQHEResearch.StaticD05FiveTrialLiftLimit

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter Topology
open scoped StaticD04
noncomputable section

theorem five_trial_all_contact_scale {p : ℕ} {i j : Fin 5}
    (hne : i ≠ j) (G : Finset (Fin 5) → Wave 5) (n : ℕ) :
    contact i j p (fiveTrialLift p n G) =
      (‖fivePacketOrbit (p-1) n‖^2)⁻¹ * contact i j p (fiveLiftOrbit (p-1) n G) := by
  have h : fiveTrialLift p n G =
      ((‖fivePacketOrbit (p-1) n‖⁻¹ : ℝ):ℂ) • fiveLiftOrbit (p-1) n G := by
    funext b
    simp only [fiveTrialLift,factorWave,Pi.smul_apply,C_mul']
  rw [h,all_contact_smul hne,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow]

theorem five_trial_all_lift_edge_limit {p : ℕ} {i j : Fin 5}
     (hne : i ≠ j) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0) :
    Tendsto (fun n : ℕ => contact i j p (fiveTrialLift p n G)) atTop
      (𝓝 ((1/10:ℝ)*∑ A ∈ fivePartitions, if i∈A ↔ j∈A then contact i j p (G A) else 0)) := by
  have hN := (five_orbit_norm_sq_limit (p-1)).inv₀ (by norm_num : (10:ℝ)≠0)
  have hE := five_common_all_lift_edge_limit hne G hG hV
  have ht := hN.mul hE
  rw [show (10:ℝ)⁻¹ = 1/10 by norm_num] at ht
  apply ht.congr
  intro n
  exact (five_trial_all_contact_scale hne G n).symm


end
end FQHEResearch.StaticD05
