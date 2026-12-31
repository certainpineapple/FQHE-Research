import FQHEResearch.StaticD05FiveTrialLiftLimit
import FQHEResearch.StaticD05FiveMissingTriple

/-! Upper-bound reduction for a four-particle subset using a single
admissible orbit lift. The local energy hypotheses refer to actual
fixed five-variable lifts and their original internal contacts. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 Filter Topology
noncomputable section

theorem five_trial_restricted_limit {p : ℕ} (hp : p=1 ∨ p=2)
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
    · simpa [hi,e] using five_trial_lift_edge_limit hp hi.ne G hG hV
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

theorem five_trial_eliminated_upper_eventually {p : ℕ} (hp : p=1 ∨ p=2)
    (I : Labels 5) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
        (1/10:ℝ)*∑ A ∈ fivePartitions,fiveRestrictedInternal p A I (G A) + ε := by
  have he : ∀ᶠ n : ℕ in atTop, restricted p I (fiveTrialLift p n G) <
      (1/10:ℝ)*∑ A ∈ fivePartitions,fiveRestrictedInternal p A I (G A) + ε :=
    (five_trial_restricted_limit hp I G hG hV).eventually_lt_const (by linarith)
  filter_upwards [he] with n hn
  have hle : eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
      restricted p I (fiveTrialLift p n G) :=
    StaticD03.minimum_le (fun F _ => restricted_nonneg p I F) (five_trial_lift_mem p n G hG)
  exact hle.trans hn.le

theorem five_contained_triples_card {I : Labels 5} (hI : I.card=4) :
    (fivePartitions.filter (fun A => A⊆I)).card=4 := by
  have he : fivePartitions.filter (fun A => A⊆I) = I.powersetCard 3 := by
    ext A
    simp [fivePartitions,and_comm]
  rw [he,Finset.card_powersetCard,hI]
  norm_num [Nat.choose]

theorem five_trial_four_upper_of_fixed_lifts {p : ℕ} (hp : p=1 ∨ p=2)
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
  filter_upwards [five_trial_eliminated_upper_eventually hp I G hG hV hε] with n hn
  linarith

end
end FQHEResearch.StaticD05.Sector
