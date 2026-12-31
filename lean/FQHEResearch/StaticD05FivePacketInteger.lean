import FQHEResearch.StaticD07Subsets

/-! Cardinality-algebra normalization for labelled five-particle packet axes. -/
namespace FQHEResearch.StaticD05
noncomputable section

def rawFiveAxis (A : Finset (Fin 5)) (i : Fin 5) : ℤ :=
  if i ∈ A then 2 else -3

private def fiveIndicator (A : Finset (Fin 5)) (i : Fin 5) : ℤ :=
  if i ∈ A then 1 else 0

private theorem fiveIndicator_sum (A : Finset (Fin 5)) :
    (∑ i, fiveIndicator A i) = (A.card : ℤ) := by
  unfold fiveIndicator
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter]

private theorem raw_five_expand (A : Finset (Fin 5)) (i : Fin 5) :
    rawFiveAxis A i = 5 * fiveIndicator A i - 3 := by
  by_cases h : i ∈ A <;> norm_num [rawFiveAxis,fiveIndicator,h]

private theorem fiveIndicator_mul (A B : Finset (Fin 5)) (i : Fin 5) :
    fiveIndicator A i * fiveIndicator B i = fiveIndicator (A ∩ B) i := by
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [fiveIndicator,Finset.mem_inter,hA,hB]

private theorem raw_five_dot_formula (A B : Finset (Fin 5)) :
    (∑ i, rawFiveAxis A i * rawFiveAxis B i) =
      25 * ((A ∩ B).card : ℤ) - 15 * (A.card : ℤ) -
        15 * (B.card : ℤ) + 45 := by
  have h (i : Fin 5) :
      rawFiveAxis A i * rawFiveAxis B i =
        25 * fiveIndicator (A ∩ B) i - 15 * fiveIndicator A i -
          15 * fiveIndicator B i + 9 := by
    rw [raw_five_expand A i,raw_five_expand B i, ← fiveIndicator_mul]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    fiveIndicator_sum,fiveIndicator_sum,fiveIndicator_sum]
  norm_num [Finset.sum_const,nsmul_eq_mul]

theorem raw_five_unit :
    ∀ A : Finset (Fin 5), A.card = 3 →
      (∑ i, rawFiveAxis A i * rawFiveAxis A i) = 30 := by
  intro A hA
  rw [raw_five_dot_formula,Finset.inter_self,hA] <;> norm_num

theorem raw_five_balance :
    ∀ A : Finset (Fin 5), A.card = 3 →
      (∑ i, rawFiveAxis A i) = 0 := by
  intro A hA
  simp_rw [raw_five_expand]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,fiveIndicator_sum,hA]
  norm_num [Finset.sum_const,nsmul_eq_mul]

private theorem five_inter_card (A B : Finset (Fin 5))
    (hA : A.card = 3) (hB : B.card = 3) (hne : A ≠ B) :
    1 ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ 2 := by
  have hu : (A ∪ B).card ≤ 5 := by
    simpa using Finset.card_le_card (Finset.subset_univ (A ∪ B))
  have hc := Finset.card_union_add_card_inter A B
  have hi : (A ∩ B).card ≤ A.card :=
    Finset.card_le_card Finset.inter_subset_left
  have hlt : (A ∩ B).card < 3 := by
    by_contra! hh
    have ea : A ∩ B = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have eb : A ∩ B = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (ea.symm.trans eb)
  omega

theorem raw_five_overlap :
    ∀ A B : Finset (Fin 5), A.card = 3 → B.card = 3 → A ≠ B →
      -20 ≤ (∑ i, rawFiveAxis A i * rawFiveAxis B i) ∧
      (∑ i, rawFiveAxis A i * rawFiveAxis B i) ≤ 20 := by
  intro A B hA hB hne
  obtain ⟨hl,hu⟩ := five_inter_card A B hA hB hne
  have hl' : (1 : ℤ) ≤ ((A ∩ B).card : ℤ) := by exact_mod_cast hl
  have hu' : ((A ∩ B).card : ℤ) ≤ 2 := by exact_mod_cast hu
  rw [raw_five_dot_formula,hA,hB]
  omega

end
end FQHEResearch.StaticD05
