import FQHEResearch.StaticD05ActualInternalBilinear

/-! Every fixed chosen 3+2 lift has a diagonal edge limit; distinct
packet contact Gram entries vanish. Hence the one common lift sum
has the exact sum of the internal diagonal limits. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter Topology
open scoped StaticD04 InnerProductSpace
noncomputable section

private theorem five_axis_internal_eq (A : Finset (Fin 5)) {i j : Fin 5}
    (h : i ∈ A ↔ j ∈ A) : fiveAxis A i = fiveAxis A j := by
  by_cases hi : i ∈ A
  · simp [fiveAxis,rawFiveAxis,hi,h.mp hi]
  · have hj : j ∉ A := fun hj => hi (h.mpr hj)
    simp [fiveAxis,rawFiveAxis,hi,hj]

private theorem five_packet_edge_limit {p : ℕ} {i j : Fin 5}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) {A : Finset (Fin 5)} (hA : A.card=3)
    (G : Wave 5) (hG : ∀ b, lower (fiveAxis A) (G b)=0) :
    Tendsto (fun n : ℕ => contact i j p (factorWave (normalizedAxisPower (fiveAxis A) n) G))
      atTop (𝓝 (if i ∈ A ↔ j ∈ A then contact i j p G else 0)) := by
  by_cases h : i ∈ A ↔ j ∈ A
  · rw [if_pos h]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (actual_internal_contact_constant hp hne (five_axis_unit hA)
      (five_axis_internal_eq A h) n G hG).symm
  · rw [if_neg h]
    exact five_fixed_cross_contact_decay hp hA hne h G

private theorem actual_bilinear_symm (p : ℕ) (i j : Fin 5) (F G : Wave 5) :
    actualContactBilinear p i j F G = actualContactBilinear p i j G F := by
  unfold actualContactBilinear
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← inner_conj_symm (weightedPairRow p i j F a) (weightedPairRow p i j G a),
    Complex.conj_re]

theorem five_distinct_packet_edge_decay {p : ℕ} {i j : Fin 5}
    (hp : p=1 ∨ p=2) (hne : i ≠ j)
    {A B : Finset (Fin 5)} (hA : A.card=3) (hB : B.card=3) (hab : A≠B)
    (F G : Wave 5)
    (hF : F∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hG : G∈Lifts (4*(p-1)) (fiveLocalInput B (p-1)))
    (hF₀ : ∀ b, lower (fiveAxis A) (F b)=0)
    (hG₀ : ∀ b, lower (fiveAxis B) (G b)=0) :
    Tendsto (fun n : ℕ => actualContactBilinear p i j
      (factorWave (normalizedAxisPower (fiveAxis A) n) F)
      (factorWave (normalizedAxisPower (fiveAxis B) n) G)) atTop (𝓝 0) := by
  by_cases ha : i ∈ A ↔ j ∈ A
  · by_cases hb : i ∈ B ↔ j ∈ B
    · exact actual_internal_bilinear_decay hp hne (five_axis_unit hA) (five_axis_unit hB)
        (five_axis_internal_eq A ha) (five_axis_internal_eq B hb)
        (five_axis_overlap hA hB hab) hF hG hF₀ hG₀
    · have ht := actual_contact_bilinear_vanish_left hp hne
        (fun n => factorWave (normalizedAxisPower (fiveAxis B) n) G)
        (fun n => factorWave (normalizedAxisPower (fiveAxis A) n) F)
        (five_fixed_cross_contact_decay hp hB hne hb G)
        (five_packet_edge_limit hp hne hA F hF₀)
      apply ht.congr
      intro n
      exact actual_bilinear_symm _ _ _ _ _
  · exact actual_contact_bilinear_vanish_left hp hne
      (fun n => factorWave (normalizedAxisPower (fiveAxis A) n) F)
      (fun n => factorWave (normalizedAxisPower (fiveAxis B) n) G)
      (five_fixed_cross_contact_decay hp hA hne ha F)
      (five_packet_edge_limit hp hne hB G hG₀)

theorem five_common_lift_edge_limit {p : ℕ} {i j : Fin 5}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)))
    (hV : ∀ A ∈ fivePartitions, ∀ b, lower (fiveAxis A) (G A b)=0) :
    Tendsto (fun n : ℕ => contact i j p (fiveLiftOrbit (p-1) n G)) atTop
      (𝓝 (∑ A ∈ fivePartitions, if i ∈ A ↔ j ∈ A then contact i j p (G A) else 0)) := by
  let e (A : Finset (Fin 5)) := if i∈A ↔ j∈A then contact i j p (G A) else 0
  let W (n : ℕ) (A : Finset (Fin 5)) := factorWave (normalizedAxisPower (fiveAxis A) n) (G A)
  have hv (A B : Finset (Fin 5)) (hA : A∈fivePartitions) (hB : B∈fivePartitions) :
      Tendsto (fun n : ℕ => actualContactBilinear p i j (W n A) (W n B)) atTop
        (𝓝 (if B=A then e A else 0)) := by
    have hcA := (Finset.mem_filter.mp hA).2
    have hcB := (Finset.mem_filter.mp hB).2
    by_cases h : B=A
    · subst B
      rw [if_pos rfl]
      simpa only [W,actual_contact_bilinear_self hp hne,e] using
        five_packet_edge_limit hp hne hcA (G A) (hV A hA)
    · rw [if_neg h]
      exact five_distinct_packet_edge_decay hp hne hcA hcB (fun he=>h he.symm) (G A) (G B)
        (hG A hA) (hG B hB) (hV A hA) (hV B hB)
  have ht := tendsto_finset_sum fivePartitions (fun A hA =>
    tendsto_finset_sum fivePartitions (fun B hB => hv A B hA hB))
  have he : (∑ A ∈ fivePartitions, ∑ B ∈ fivePartitions, if B=A then e A else 0) =
      ∑ A ∈ fivePartitions, e A := by
    refine Finset.sum_congr rfl fun A hA => ?_
    simp [hA]
  rw [he] at ht
  apply ht.congr
  intro n
  exact (actual_contact_sum_gram fivePartitions hp hne (W n)).symm

end
end FQHEResearch.StaticD05
