import FQHEResearch.StaticD05FivePacketPhaseTransport
import FQHEResearch.StaticD05NearProductNorthEnergy

/-! For every physical partition the normalized tail of any common
lift of the true unnormalized orbit has near-minimal internal
energy. Both north and total lower bounds are uniform over all
lifts, not merely a selected trial lift. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open scoped StaticD04 Topology
noncomputable section

def unitUniformAxis (s : ℕ) : Axis s := fun _=>(Real.sqrt (s:ℝ))⁻¹

theorem unit_uniform_axis_unit {s : ℕ} (hs : 0<s) : dot (unitUniformAxis s) (unitUniformAxis s)=1 := by
  have h : (0:ℝ)<s := by exact_mod_cast hs
  have hr : Real.sqrt (s:ℝ)≠0 := (Real.sqrt_pos.2 h).ne'
  unfold dot unitUniformAxis
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_inv_rev,← pow_two,Real.sq_sqrt h.le,mul_inv_cancel₀ h.ne']

theorem five_eta_eventually_small (D : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, D≤n ∧ eta (2/3:ℝ) D n≤ε := by
  obtain ⟨m,hm,hr⟩ := ((eventually_ge_atTop D).and
    ((etaRatio_limit (2/3:ℝ) D).eventually_lt_const
      (by norm_num : (2/3:ℝ)<1))).exists
  have ht := (eta_tail (by norm_num : (0:ℝ)≤2/3) hm hr).2
  exact (eventually_ge_atTop D).and (ht.eventually_le_const hε)

theorem five_partition_near_tail_lower {p : ℕ} (hp : p=1 ∨ p=2)
    (A : Finset (Fin 5)) (hA : A∈fivePartitions) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      let G := normalizedOccupiedWave (fiveAxis A) n F
      minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r))-ε <
        jointNorthEnergy p r G+jointSouthEnergy p r G ∧
      trimer p (3*(p-1)) (normalizedTriple (p-1))-ε<jointNorthEnergy p r G := by
  let hAc : A.card=3 := (Finset.mem_filter.mp hA).2
  let r := fivePartitionEquiv A hAc
  let u := unitUniformAxis 3
  let v := unitUniformAxis 2
  have hu : dot u u=1 := unit_uniform_axis_unit (by decide)
  have hv : dot v v=1 := unit_uniform_axis_unit (by decide)
  obtain ⟨δ₁,hδ₁,h₁⟩ := near_product_joint_energy_lower hp r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) hε
  obtain ⟨δ₂,hδ₂,h₂⟩ := near_product_north_energy_lower hp r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) hε
  have hmin : 0<min δ₁ δ₂ := lt_min hδ₁ hδ₂
  filter_upwards [five_eta_eventually_small (4*(p-1))
    (show 0<min δ₁ δ₂/18 by positivity)] with n hn F hF
  let G := normalizedOccupiedWave (fiveAxis A) n F
  let K := (fiveShuffle A^(p-1))⁻¹ • G
  have hdeg : Degree (4*(p-1)) G :=
    normalized_occupied_wave_degree _ n _ (fun b=>(hF.2 b).grade)
  have hkdeg : Degree (4*(p-1)) K := five_phase_degrees A p hdeg
  have hclose : ‖K (fun _=>false)-jointLocalInput p r‖≤9*eta (2/3:ℝ) (4*(p-1)) n := by
    rw [show ‖K (fun _=>false)-jointLocalInput p r‖=
      ‖G (fun _=>false)-fiveLocalInput A (p-1)‖ from five_phase_distance A hAc p G]
    change ‖normalizedOccupiedTail (fiveAxis A) n (F (fun _=>false))-fiveLocalInput A (p-1)‖≤_
    rw [hF.1]
    exact five_orbit_normalized_tail_error hA hn.1
  have hh : ‖K (fun _=>false)-jointLocalInput p r‖ < min δ₁ δ₂ := by linarith [hn.2]
  have H₁ := h₁ K hkdeg (hh.trans_le (min_le_left _ _))
  have H₂ := h₂ K hkdeg (hh.trans_le (min_le_right _ _))
  rw [show jointNorthEnergy p r K=jointNorthEnergy p r G from five_phase_joint_north A hAc hp G,
      show jointSouthEnergy p r K=jointSouthEnergy p r G from five_phase_joint_south A hAc hp G] at H₁
  rw [show jointNorthEnergy p r K=jointNorthEnergy p r G from five_phase_joint_north A hAc hp G] at H₂
  exact ⟨H₁,H₂⟩

end
end FQHEResearch.StaticD05
