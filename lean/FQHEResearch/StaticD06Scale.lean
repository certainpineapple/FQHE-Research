import FQHEResearch.StaticD06Connected

/-! Homogeneity of the labelled variational energies. The constrained
lifts do not have to be of unit norm. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

variable {M p : ℕ} {x : P 4} {z : ℂ}

theorem lift_scale {F : Wave 4} (h : F ∈ Lifts M x) (a : ℂ) :
    a • F ∈ Lifts M (a • x) := by
  refine ⟨by rw [Pi.smul_apply,h.1],fun s => ?_⟩
  rw [Pi.smul_apply,← C_mul']
  exact (h.2 _).scale _

theorem minimum_scale (hx : Relative 4 M x) (hz : z ≠ 0) (q : Wave 4 → ℝ)
    (h : ∀ F, 0 ≤ q F) (he : ∀ F, q (z • F) = ‖z‖^2 * q F) :
    minimum q (Lifts M (z • x)) = ‖z‖^2 * minimum q (Lifts M x) := by
  apply le_antisymm
  · rw [← div_le_iff₀' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))]
    apply le_minimum ⟨_,lowest_mem hx⟩
    intro F hF
    rw [div_le_iff₀' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)),← he]
    exact minimum_le (fun F _ => h F) (lift_scale hF z)
  · apply le_minimum ⟨_,lift_scale (lowest_mem hx) z⟩
    intro F hF
    have hg := lift_scale hF z⁻¹
    rw [inv_smul_smul₀ hz] at hg
    refine (mul_le_mul_of_nonneg_left (minimum_le (fun G _ => h G) hg) (sq_nonneg _)).trans_eq ?_
    rw [← he,smul_inv_smul₀ hz]

theorem mass_scale (M : ℕ) (z : ℂ) (x : P 4) :
    fockMass M (z • x) = ‖z‖^2 * fockMass M x := by
  rw [fockMass,fockMass,map_smul,norm_smul,mul_pow,mul_div_assoc]

theorem oscillator_scale (p M : ℕ) (e : Edge) (z : ℂ) (F : Wave 4) :
    oscillatorContact p M e (z • F) = ‖z‖^2 * oscillatorContact p M e F := by
  simp only [oscillatorContact,map_smul,mass_scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem osc_scale (hx : Relative 4 M x) (hz : z ≠ 0) (p : ℕ) :
    oscConnected p M (z • x) = ‖z‖^2 * oscConnected p M x := by
  have he (e : Edge) : singleValue p M e (z • x) = ‖z‖^2 * singleValue p M e x :=
    minimum_scale hx hz _ (oscillator_nonneg p M e) (oscillator_scale p M e z)
  have hw : oscFull p M (z • x) = ‖z‖^2 * oscFull p M x :=
    minimum_scale hx hz (oscTotal p M) (fun F => Finset.sum_nonneg fun _ _ =>
      oscillator_nonneg _ _ _ _) (fun F => by simp [oscTotal,oscillator_scale,Finset.mul_sum])
  have hc (t : Fin 7) : oscCut p M (z • x) t = ‖z‖^2 * oscCut p M x t := by
    refine minimum_scale hx hz (oscPart p M t) (fun F => ?_) (fun F => ?_)
    · refine Finset.sum_nonneg fun e _ => ?_
      split
      · exact oscillator_nonneg _ _ _ _
      · exact le_rfl
    · simp only [oscPart,oscillator_scale,Finset.mul_sum,mul_ite,mul_zero]
  simp only [oscConnected,hw,he,hc,mul_add,mul_sub,Finset.mul_sum,mul_ite,mul_zero]

end
end FQHEResearch.StaticD06
