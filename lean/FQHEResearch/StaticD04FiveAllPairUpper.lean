import FQHEResearch.StaticD04FiveAllFourUpper
import FQHEResearch.StaticD05FiveFixedDoubleBoost

/-! For p≥3 a whole physical five-packet need not have the
pair divisor globally. The negative E2 contribution is nevertheless
asymptotically zero: choose a genuine boost only on each internal
pair of each fixed packet; crossing pairs vanish by separation. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial Filter Topology
open scoped StaticD04
noncomputable section

theorem five_internal_boost_fixed {A : Labels 5} (hA : A.card=3) {i j : Fin 5}
    (hij : i<j) (hi : i∈A ↔ j∈A) (l : ℕ) :
    ∃ G∈Lifts (4*l) (fiveLocalInput A l),
      (∀ b,lower (fiveAxis A) (G b)=0) ∧ contact i j (l+1) G=0 := by
  have he : (i,j)∈fiveInternal A := by simp [fiveInternal,hij,hi]
  have hd : (X j-X i : P 5)^l ∣ fiveLocalInput A l := by
    unfold fiveLocalInput fiveSignedBase
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (five_packet_base_dvd he l) _) _
  have hV : fiveAxis A i=fiveAxis A j := by
    by_cases h : i∈A
    · simp [fiveAxis,rawFiveAxis,h,hi.mp h]
    · have hn : j∉A := fun hj=>h (hi.mpr hj)
      simp [fiveAxis,rawFiveAxis,h,hn]
  refine ⟨boost i j l (lowest (fiveLocalInput A l)),
    boost_lifts hij.ne l (lowest_mem (five_local_input_relative hA l)),?_,?_⟩
  · intro b
    exact boost_vacuum hV l _ (fun c=>by
      unfold lowest
      split_ifs
      · exact five_local_input_vacuum A l
      · simp) b
  · exact boost_zero hij.ne (lowest_dvd hd)

theorem five_pair_restricted_internal (p : ℕ) (A : Labels 5) {i j : Fin 5}
    (hij : i<j) (F : Wave 5) :
    fiveRestrictedInternal p A {i,j} F =
      if i∈A ↔ j∈A then contact i j p F else 0 := by
  unfold fiveRestrictedInternal
  simp [Finset.sum_insert,hij.ne,hij.ne.symm,hij,not_lt_of_ge hij.le]

theorem five_pair_all_upper {p : ℕ} (hp : 1≤p) {I : Labels 5} (hI : I.card=2)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,eliminated p (n+4*(p-1)) (fivePhysicalTrial p n) I≤ε := by
  classical
  have hpair : ∀ J : Labels 5,J.card=2 → ∃ i j : Fin 5,i<j ∧ J={i,j} := by decide +kernel
  obtain ⟨i,j,hij,rfl⟩ := hpair I hI
  have hfixed : ∀ A∈fivePartitions,∃ G∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)),
      (∀ b,lower (fiveAxis A) (G b)=0) ∧ fiveRestrictedInternal p A {i,j} G=0 := by
    intro A ha
    have hA : A.card=3 := (Finset.mem_filter.mp ha).2
    by_cases h : i∈A ↔ j∈A
    · obtain ⟨G,hG,hV,hz⟩ := five_internal_boost_fixed hA hij h (p-1)
      refine ⟨G,hG,hV,?_⟩
      rw [five_pair_restricted_internal p A hij,if_pos h]
      rwa [show p-1+1=p by omega] at hz
    · refine ⟨lowest (fiveLocalInput A (p-1)),lowest_mem (five_local_input_relative hA _),?_,?_⟩
      · intro b; unfold lowest; split_ifs
        · exact five_local_input_vacuum A _
        · simp
      · rw [five_pair_restricted_internal p A hij,if_neg h]
  let G : Labels 5 → Wave 5 := fun A=>if h : A∈fivePartitions then Classical.choose (hfixed A h) else 0
  have hG (A : Labels 5) (ha : A∈fivePartitions) :
      G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)) := by
    simp only [G,dif_pos ha]
    exact (Classical.choose_spec (hfixed A ha)).1
  have hV (A : Labels 5) (ha : A∈fivePartitions) (b : Pattern 5) :
      lower (fiveAxis A) (G A b)=0 := by
    simp only [G,dif_pos ha]
    exact (Classical.choose_spec (hfixed A ha)).2.1 b
  have hE (A : Labels 5) (ha : A∈fivePartitions) : fiveRestrictedInternal p A {i,j} (G A)=0 := by
    simp only [G,dif_pos ha]
    exact (Classical.choose_spec (hfixed A ha)).2.2
  filter_upwards [five_trial_all_eliminated_upper_eventually {i,j} G hG hV hε] with n h
  have hz : (∑ A∈fivePartitions,fiveRestrictedInternal p A {i,j} (G A))=0 :=
    Finset.sum_eq_zero hE
  simpa [hz] using h

end
end FQHEResearch.StaticD05.Sector
