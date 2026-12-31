import FQHEResearch.StaticD04FiveAllTrialLiftLimit
import FQHEResearch.StaticD05FiveFourActualUpper

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial Filter Topology
open scoped StaticD04
noncomputable section

theorem five_trial_all_restricted_limit {p : ℕ}
    (I : Labels 5) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0) :
    Tendsto (fun n : ℕ => restricted p I (fiveTrialLift p n G)) atTop
      (𝓝 ((1/10:ℝ)*∑ A ∈ fivePartitions, fiveRestrictedInternal p A I (G A))) := by
  let e (A : Finset (Fin 5)) (i j : Fin 5) :=
    if i<j ∧ (i∈A ↔ j∈A) then contact i j p (G A) else 0
  have h (i j : Fin 5) :
      Tendsto (fun n : ℕ => if i<j then contact i j p (fiveTrialLift p n G) else 0)
        atTop (𝓝 ((1/10:ℝ)*∑ A ∈ fivePartitions,e A i j)) := by
    by_cases hi : i<j
    · simpa [hi,e] using five_trial_all_lift_edge_limit hi.ne G hG hV
    · simpa [hi,e] using (tendsto_const_nhds (x := (0:ℝ)) : Tendsto (fun _ : ℕ => 0) atTop (𝓝 0))
  have ht := tendsto_finset_sum I (fun i _ => tendsto_finset_sum I (fun j _ => h i j))
  have he : (∑ i ∈ I,∑ j ∈ I,(1/10:ℝ)*∑ A ∈ fivePartitions,e A i j) =
      (1/10:ℝ)*∑ A ∈ fivePartitions,fiveRestrictedInternal p A I (G A) := by
    simp only [← Finset.mul_sum]
    apply congrArg ((1/10:ℝ)*·)
    calc
      _ = ∑ i ∈ I,∑ A ∈ fivePartitions,∑ j ∈ I,e A i j := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        rfl
  rw [he] at ht
  exact ht

theorem five_trial_all_eliminated_upper_eventually {p : ℕ}
    (I : Labels 5) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
        (1/10:ℝ)*∑ A ∈ fivePartitions,fiveRestrictedInternal p A I (G A) + ε := by
  have he : ∀ᶠ n : ℕ in atTop, restricted p I (fiveTrialLift p n G) <
      (1/10:ℝ)*∑ A ∈ fivePartitions,fiveRestrictedInternal p A I (G A) + ε :=
    (five_trial_all_restricted_limit I G hG hV).eventually_lt_const (by linarith)
  filter_upwards [he] with n hn
  have hle : eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
      restricted p I (fiveTrialLift p n G) :=
    StaticD03.minimum_le (fun F _ => restricted_nonneg p I F) (five_trial_lift_mem p n G hG)
  exact hle.trans hn.le

theorem five_trial_all_four_upper_of_fixed_lifts {p : ℕ}
    {I : Labels 5} (hI : I.card=4) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0)
    {eA : ℝ} (hE : ∀ A ∈ fivePartitions,
      fiveRestrictedInternal p A I (G A) ≤ if A⊆I then eA else 0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤ (2/5:ℝ)*eA+ε := by
  have hs : (∑ A ∈ fivePartitions,fiveRestrictedInternal p A I (G A)) ≤ 4*eA := by
    refine (Finset.sum_le_sum hE).trans_eq ?_
    rw [← Finset.sum_filter,Finset.sum_const,five_contained_triples_card hI,nsmul_eq_mul]
    norm_num
  filter_upwards [five_trial_all_eliminated_upper_eventually I G hG hV hε] with n hn
  linarith


theorem five_contained_all_triple_fixed_lift {p : ℕ}
    {A I : Labels 5} (hA : A.card=3) (hI : I.card=4) (hAI : A⊆I)
    {ε : ℝ} (hε : 0<ε) :
    ∃ G∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)),
      (∀ b, lower (fiveAxis A) (G b)=0) ∧
      fiveRestrictedInternal p A I G ≤ actualNorthEnergy p+ε := by
  let l := p-1
  let r := fivePartitionEquiv A hA
  obtain ⟨F,hF,hE⟩ := actual_north_approx p hε
  let c : ℂ := fiveShuffle A^l
  let F' := c • F
  have hF' : F' ∈ Lifts (3*l) (C c*normalizedTriple l) := by
    have h : F' = factorWave (C c) F := by funext b; simp [F',factorWave,C_mul']
    rw [h]
    exact scalar_lifts c hF
  let G := clusterTensorLift r F' (lowest (normalizedDimer l))
  have hD := lowest_mem (normalized_dimer_relative l)
  have hL : G∈Lifts (4*l) (fiveLocalInput A l) := by
    rw [five_local_input_split A hA,show 4*l=3*l+l by omega]
    exact cluster_tensor_lift_mem r hF' hD
  refine ⟨G,hL,?_,?_⟩
  · exact cluster_tensor_lift_vacuum r hF' hD (fiveAxis A)
      (five_partition_axis_left A hA) (five_partition_axis_right A hA)
  have hcn : ‖c‖=1 := by simp [c,norm_pow,five_shuffle_norm]
  have hcost : fiveRestrictedInternal p A I G = ∑ k,tripleEdge p k F := by
    unfold fiveRestrictedInternal
    have hprod : (∑ e ∈ I ×ˢ I,
        if e.1<e.2 ∧ (e.1∈A ↔ e.2∈A) then contact e.1 e.2 p G else 0) =
        ∑ i ∈ I,∑ j ∈ I,if i<j ∧ (i∈A ↔ j∈A) then contact i j p G else 0 := by
      rw [Finset.sum_product]
    rw [← hprod,← Finset.sum_filter,contained_internal_edge_set hA hI hAI,
      Finset.sum_image (triple_edge_image_inj A hA).injOn]
    refine Finset.sum_congr rfl fun k _ => ?_
    change contact (clusterLeft r (edge k).1) (clusterLeft r (edge k).2) p G = tripleEdge p k F
    rw [show G = clusterTensorLift r F' (lowest (normalizedDimer l)) from rfl,
      cluster_left_contact_lowest r _ _ p F' (normalized_dimer_norm l)]
    change contact (edge k).1 (edge k).2 p (c • F) = _
    rw [all_contact_smul (edge_ne k),hcn,one_pow,one_mul]
    rfl
  exact hcost.le.trans hE


theorem five_four_all_upper_actual_north {p : ℕ} (hp : 1≤p)
    {I : Labels 5} (hI : I.card=4) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
        (2/5:ℝ)*actualNorthEnergy p+ε := by
  classical
  have hfixed : ∀ A∈fivePartitions,
      ∃ G∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)),
        (∀ b, lower (fiveAxis A) (G b)=0) ∧
        fiveRestrictedInternal p A I G ≤
          if A⊆I then actualNorthEnergy p+ε/2 else 0 := by
    intro A ha
    have hA : A.card=3 := (Finset.mem_filter.mp ha).2
    by_cases hAI : A⊆I
    · rw [if_pos hAI]
      exact five_contained_all_triple_fixed_lift hA hI hAI (half_pos hε)
    · rw [if_neg hAI]
      obtain ⟨G,hG,hV,hE⟩ := five_fixed_missing_triple_internal_zero hA hI hAI (p-1)
      have he : p-1+1=p := by omega
      refine ⟨G,hG,hV,?_⟩
      rw [he] at hE
      exact hE.le
  let G : Finset (Fin 5) → Wave 5 :=
    fun A => if h : A∈fivePartitions then Classical.choose (hfixed A h) else 0
  have hG (A : Labels 5) (ha : A∈fivePartitions) :
      G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)) := by
    simp only [G,dif_pos ha]
    exact (Classical.choose_spec (hfixed A ha)).1
  have hV (A : Labels 5) (ha : A∈fivePartitions) (b : Pattern 5) :
      lower (fiveAxis A) (G A b)=0 := by
    simp only [G,dif_pos ha]
    exact (Classical.choose_spec (hfixed A ha)).2.1 b
  have hE (A : Labels 5) (ha : A∈fivePartitions) :
      fiveRestrictedInternal p A I (G A) ≤ if A⊆I then actualNorthEnergy p+ε/2 else 0 := by
    simp only [G,dif_pos ha]
    exact (Classical.choose_spec (hfixed A ha)).2.2
  filter_upwards [five_trial_all_four_upper_of_fixed_lifts hI G hG hV hE (half_pos hε)]
    with n hn
  linarith

theorem five_four_all_average_actual_north {p : ℕ} (hp : 1≤p)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      fiveElimAverage p (n+4*(p-1)) (fivePhysicalTrial p n) 4 ≤
        (2/5:ℝ)*actualNorthEnergy p+ε := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ I∈fiveBucket 4,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
        (2/5:ℝ)*actualNorthEnergy p+ε := by
    apply (eventually_all_finset _).mpr
    intro I hI
    exact five_four_all_upper_actual_north hp ((Finset.mem_filter.mp hI).2) hε
  filter_upwards [h] with n hn
  have hs := Finset.sum_le_sum hn
  rw [Finset.sum_const,five_bucket_cards.2.1,nsmul_eq_mul] at hs
  rw [fiveElimAverage,fiveElimSum,five_bucket_cards.2.1]
  linarith


end
end FQHEResearch.StaticD05.Sector
