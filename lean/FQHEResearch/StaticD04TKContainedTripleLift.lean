import FQHEResearch.StaticD04TKMissingTripleLift
import FQHEResearch.StaticD04TKExactRadius
import FQHEResearch.StaticD04PhysicalIsolatedRadius
import FQHEResearch.StaticD04FiveExactLocalBinding
import FQHEResearch.StaticD04NorthMinLift

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem tk_north_minimizing_lift :
    ∃ F∈Lifts 3 (normalizedTriple 1),
      (∑ k,tripleEdge 2 k F)=actualNorthEnergy 2 ∧ waveFischerMass F≤4 := by
  exact d04_north_minimizing_lift_of_radius 1 StaticD03.TK.A StaticD03.TK.B
    StaticD03.TK.tk_coordinate_radius

theorem tk_contained_triple_fixed_lift {A I : Labels 5} (hA : A.card=3)
    (hI : I.card=4) (hAI : A⊆I) :
    ∃ G∈Lifts 4 (fiveLocalInput A 1), (∀ b,lower (fiveAxis A) (G b)=0) ∧
      fiveRestrictedInternal 2 A I G=actualNorthEnergy 2 ∧ waveFischerMass G≤4 := by
  let r := fivePartitionEquiv A hA
  obtain ⟨F,hF,hE,hmass⟩ := tk_north_minimizing_lift
  let c : ℂ := fiveShuffle A^1
  let F' := c • F
  have hF' : F'∈Lifts 3 (C c*normalizedTriple 1) := by
    have h : F'=factorWave (C c) F := by funext b; simp [F',factorWave,C_mul']
    rw [h]
    exact scalar_lifts c hF
  let G := clusterTensorLift r F' (lowest (normalizedDimer 1))
  have hD := lowest_mem (normalized_dimer_relative 1)
  have hL : G∈Lifts 4 (fiveLocalInput A 1) := by
    rw [five_local_input_split A hA]
    exact cluster_tensor_lift_mem r hF' hD
  have hc : ‖c‖=1 := by simp [c,norm_pow,five_shuffle_norm]
  refine ⟨G,hL,cluster_tensor_lift_vacuum r hF' hD (fiveAxis A)
    (five_partition_axis_left A hA) (five_partition_axis_right A hA),?_,?_⟩
  · have hcost : fiveRestrictedInternal 2 A I G = ∑ k,tripleEdge 2 k F := by
      unfold fiveRestrictedInternal
      have hprod : (∑ e ∈ I ×ˢ I,
          if e.1<e.2 ∧ (e.1∈A ↔ e.2∈A) then contact e.1 e.2 2 G else 0) =
          ∑ i ∈ I,∑ j ∈ I,if i<j ∧ (i∈A ↔ j∈A) then contact i j 2 G else 0 := by
        rw [Finset.sum_product]
      rw [← hprod,← Finset.sum_filter,contained_internal_edge_set hA hI hAI,
        Finset.sum_image (triple_edge_image_inj A hA).injOn]
      refine Finset.sum_congr rfl fun k _=>?_
      change contact (clusterLeft r (edge k).1) (clusterLeft r (edge k).2) 2 G = tripleEdge 2 k F
      rw [show G=clusterTensorLift r F' (lowest (normalizedDimer 1)) from rfl,
        cluster_left_contact_lowest r _ _ 2 F' (normalized_dimer_norm 1)]
      change contact (edge k).1 (edge k).2 2 (c • F)=_
      rw [actual_contact_smul (Or.inr rfl) (edge_ne k),hc,one_pow,one_mul]
      rfl
    exact hcost.trans hE
  · change waveFischerMass (clusterTensorLift r F' (lowest (normalizedDimer 1)))≤4
    rw [cluster_tensor_wave_mass,lowest_wave_mass,normalized_dimer_norm,one_pow,mul_one]
    change waveFischerMass (c • F)≤4
    rw [ChartBinding.wave_mass_scale,hc,one_pow,one_mul]
    exact hmass

theorem tk_four_subset_fixed_lift {A I : Labels 5} (hA : A.card=3) (hI : I.card=4) :
    ∃ G∈Lifts 4 (fiveLocalInput A 1), (∀ b,lower (fiveAxis A) (G b)=0) ∧
      fiveRestrictedInternal 2 A I G≤(if A⊆I then actualNorthEnergy 2 else 0) ∧
      waveFischerMass G≤4 := by
  by_cases h : A⊆I
  · obtain ⟨G,hG,hv,he,hm⟩:=tk_contained_triple_fixed_lift hA hI h
    exact ⟨G,hG,hv,by simpa [h] using he.le,hm⟩
  · obtain ⟨G,hG,hv,he,hm⟩:=tk_missing_triple_fixed_lift hA hI h
    exact ⟨G,hG,hv,by simpa [h] using he.le,hm⟩

end
end FQHEResearch.StaticD05.Sector
