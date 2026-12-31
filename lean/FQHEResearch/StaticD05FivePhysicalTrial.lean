import FQHEResearch.StaticD05FivePacketGram
import FQHEResearch.StaticD07Decay
import FQHEResearch.StaticD05GaussianFive

/-! Eventual existence of a genuine normalized physical five-particle
trial at every sufficiently large packet occupation. This proves only
the normalization/physical input; Schur energies remain separate. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial StaticD07 Filter
open scoped StaticD04 Topology
noncomputable section

theorem five_eta_small_eventually (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4*l ≤ n ∧ eta (2/3 : ℝ) (4*l) n ≤ 1/20 := by
  obtain ⟨m,hm,hr⟩ := ((eventually_ge_atTop (4*l)).and
    ((etaRatio_limit (2/3 : ℝ) (4*l)).eventually_lt_const
      (by norm_num : (2/3 : ℝ) < 1))).exists
  have ht := (eta_tail (by norm_num : (0:ℝ) ≤ 2/3) hm hr).2
  exact (eventually_ge_atTop (4*l)).and
    (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/20))

def fivePhysicalTrial (p n : ℕ) : P 5 :=
  C ((‖fivePacketOrbit (p-1) n‖⁻¹ : ℝ) : ℂ) * fivePacketOrbit (p-1) n

theorem five_trial_relative (p n : ℕ) :
    Relative 5 (n+4*(p-1)) (fivePhysicalTrial p n) :=
  (five_packet_orbit_relative (p-1) n).scale _

theorem five_trial_physical (p n : ℕ) : Physical p (fivePhysicalTrial p n) := by
  intro i j hne
  unfold fivePhysicalTrial
  rw [map_mul,rename_C,five_packet_orbit_swap _ _ hne]
  ring

theorem five_trial_norm {p n : ℕ} (hn : 4*(p-1) ≤ n)
    (hsmall : eta (2/3 : ℝ) (4*(p-1)) n ≤ 1/20) :
    ‖fivePhysicalTrial p n‖ = 1 := by
  have hne := five_packet_orbit_nonzero hn hsmall
  unfold fivePhysicalTrial
  rw [C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)

theorem five_trial_mem_units_eventually (p : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      fivePhysicalTrial p n ∈ Sector.units 5 p (n+4*(p-1)) := by
  filter_upwards [five_eta_small_eventually (p-1)] with n hn
  rw [Sector.units_eq]
  exact ⟨five_trial_relative p n,five_trial_physical p n,five_trial_norm hn.1 hn.2⟩

end
end FQHEResearch.StaticD05
