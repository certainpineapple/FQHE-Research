import FQHEResearch.StaticD04FiveAllPairUpper
import FQHEResearch.StaticD04FiveAllNormalizedLower
import FQHEResearch.StaticD04AllPWidthBounded
import FQHEResearch.StaticD04FiveAllDegreeNull

/-! Literal arbitrary-p five-particle connected form. The two-body
subtraction is retained and controlled by actual fixed lifts, not
dropped using the p=1,2 special case. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 Filter
open scoped StaticD04 Topology
noncomputable section

theorem five_two_bucket_card : (fiveBucket 2).card=10 := by decide +kernel

theorem all_connected_five_averages (p M : ℕ) (x : P 5) :
    connected p M x = fiveElimAverage p M x 5-5*fiveElimAverage p M x 4+
      10*fiveElimAverage p M x 3-fiveElimSum p M x 2 := by
  have h (I : Labels 5) (hI : I∈subsets 5) :
      (sign I:ℝ)*eliminated p M x I =
        (if I.card=5 then eliminated p M x I else 0)-
        (if I.card=4 then eliminated p M x I else 0)+
        (if I.card=3 then eliminated p M x I else 0)-
        (if I.card=2 then eliminated p M x I else 0) := by
    have h₂ : 2≤I.card := (Finset.mem_filter.mp hI).2
    have h₅ : I.card≤5 := by simpa using Finset.card_le_univ I
    rcases (show I.card=2 ∨ I.card=3 ∨ I.card=4 ∨ I.card=5 by omega)
      with hcard2 | hcard3 | hcard4 | hcard5
    · norm_num [sign,hcard2]
    · norm_num [sign,hcard3]
    · norm_num [sign,hcard4]
    · norm_num [sign,hcard5]
  calc
    _ = ∑ I∈subsets 5,((if I.card=5 then eliminated p M x I else 0)-
        (if I.card=4 then eliminated p M x I else 0)+
        (if I.card=3 then eliminated p M x I else 0)-
        (if I.card=2 then eliminated p M x I else 0)) := Finset.sum_congr rfl h
    _ = fiveElimSum p M x 5-fiveElimSum p M x 4+
        fiveElimSum p M x 3-fiveElimSum p M x 2 := by
      simp only [fiveElimSum,fiveBucket,Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _ = _ := by
      unfold fiveElimAverage
      rw [five_bucket_cards.1,five_bucket_cards.2.1,five_bucket_cards.2.2]
      simp only [Finset.card_singleton,Nat.cast_one,div_one,Nat.cast_ofNat]
      ring

theorem five_two_sum_all_upper {p : ℕ} (hp : 1≤p) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      fiveElimSum p (n+4*(p-1)) (fivePhysicalTrial p n) 2≤10*ε := by
  have h : ∀ᶠ n : ℕ in atTop,∀ I∈fiveBucket 2,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I≤ε := by
    apply (eventually_all_finset _).mpr
    intro I hI
    exact five_pair_all_upper hp ((Finset.mem_filter.mp hI).2) hε
  filter_upwards [h] with n hn
  exact (Finset.sum_le_sum hn).trans_eq (by simp [five_two_bucket_card,nsmul_eq_mul])

theorem five_all_connected_eventually {p : ℕ} (hp : 1≤p) {γ : ℝ}
    (hg : ∀ A (hA : A∈fivePartitions),
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      actualNorthEnergy p+γ≤minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      fivePhysicalTrial p n∈units 5 p (n+4*(p-1)) ∧
      γ-ε≤connected p (n+4*(p-1)) (fivePhysicalTrial p n) := by
  have hsmall : 0<ε/26 := by positivity
  filter_upwards [five_full_all_average_lower hg hsmall,five_four_all_average_actual_north hp hsmall,
    five_triple_all_average_lower (p:=p) hsmall,five_two_sum_all_upper hp hsmall,
    five_trial_mem_units_eventually p] with n h5 h4 h3 h2 hu
  refine ⟨hu,?_⟩
  rw [all_connected_five_averages]
  linarith

end
end FQHEResearch.StaticD05.Sector
