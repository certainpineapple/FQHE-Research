import FQHEResearch.StaticD05FiveFixedContainedTriple
import FQHEResearch.StaticD05FiveFourUpper
import FQHEResearch.StaticD05FiveSignedAverages

/-! Construct all ten fixed lifts for each four-particle subset, and
obtain the actual normalized E4 upper bound in terms of the actual
normalized local trimer infimum. No unknown optimizer is estimated. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 Filter
noncomputable section

theorem five_four_upper_actual_north {p : ℕ} (hp : p=1 ∨ p=2)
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
      exact five_contained_triple_fixed_lift hp hA hI hAI (half_pos hε)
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
  filter_upwards [five_trial_four_upper_of_fixed_lifts hp hI G hG hV hE (half_pos hε)]
    with n hn
  linarith

theorem five_four_average_actual_north {p : ℕ} (hp : p=1 ∨ p=2)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      fiveElimAverage p (n+4*(p-1)) (fivePhysicalTrial p n) 4 ≤
        (2/5:ℝ)*actualNorthEnergy p+ε := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ I∈fiveBucket 4,
      eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I ≤
        (2/5:ℝ)*actualNorthEnergy p+ε := by
    apply (eventually_all_finset _).mpr
    intro I hI
    exact five_four_upper_actual_north hp ((Finset.mem_filter.mp hI).2) hε
  filter_upwards [h] with n hn
  have hs := Finset.sum_le_sum hn
  rw [Finset.sum_const,five_bucket_cards.2.1,nsmul_eq_mul] at hs
  rw [fiveElimAverage,fiveElimSum,five_bucket_cards.2.1]
  linarith

end
end FQHEResearch.StaticD05.Sector
