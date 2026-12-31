import FQHEResearch.StaticD04AllOrderNearProduct
import FQHEResearch.StaticD05FivePartitionNearTail

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open scoped StaticD04 Topology
noncomputable section

theorem five_phase_all_contact (A : Finset (Fin 5)) {p : ℕ}
    {i j : Fin 5} (hne : i≠j) (F : Wave 5) :
    contact i j p ((fiveShuffle A^(p-1))⁻¹ • F)=contact i j p F := by
  rw [all_contact_smul hne]
  simp [norm_inv,norm_pow,five_shuffle_norm]

theorem five_phase_all_joint_north (A : Finset (Fin 5)) (hA : A.card=3)
    {p : ℕ}  (F : Wave 5) :
    jointNorthEnergy p (fivePartitionEquiv A hA) ((fiveShuffle A^(p-1))⁻¹ • F)=
      jointNorthEnergy p (fivePartitionEquiv A hA) F := by
  unfold jointNorthEnergy
  apply Finset.sum_congr rfl
  intro k hk
  have hi : Function.Injective (clusterLeft (fivePartitionEquiv A hA)) :=
    (fivePartitionEquiv A hA).injective.comp Sum.inl_injective
  exact five_phase_all_contact A (fun h=>edge_ne k (hi h)) F

theorem five_phase_all_joint_south (A : Finset (Fin 5)) (hA : A.card=3)
    {p : ℕ}  (F : Wave 5) :
    jointSouthEnergy p (fivePartitionEquiv A hA) ((fiveShuffle A^(p-1))⁻¹ • F)=
      jointSouthEnergy p (fivePartitionEquiv A hA) F := by
  have hi : Function.Injective (clusterRight (fivePartitionEquiv A hA)) :=
    (fivePartitionEquiv A hA).injective.comp Sum.inr_injective
  exact five_phase_all_contact A (fun h=>(by decide : (0:Fin 2)≠1) (hi h)) F


theorem five_partition_all_near_tail_lower {p : ℕ}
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
  obtain ⟨δ₁,hδ₁,h₁⟩ := near_product_all_joint_energy_lower r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) hε
  obtain ⟨δ₂,hδ₂,h₂⟩ := near_product_all_north_energy_lower r u v hu hv (fun _ _=>rfl) (fun _ _=>rfl) hε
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
  rw [show jointNorthEnergy p r K=jointNorthEnergy p r G from five_phase_all_joint_north A hAc G,
      show jointSouthEnergy p r K=jointSouthEnergy p r G from five_phase_all_joint_south A hAc G] at H₁
  rw [show jointNorthEnergy p r K=jointNorthEnergy p r G from five_phase_all_joint_north A hAc G] at H₂
  exact ⟨H₁,H₂⟩


end
end FQHEResearch.StaticD05
