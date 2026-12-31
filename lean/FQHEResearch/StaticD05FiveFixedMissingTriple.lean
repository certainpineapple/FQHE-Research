import FQHEResearch.StaticD05FiveFixedDoubleBoost

/-! Missing-triple case of the fixed local lift, with exact separation
vacuum as well as simultaneous internal contact zero. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

private theorem card_two_ordered (S : Finset (Fin 5)) (hS : S.card = 2) :
    ∃ i j : Fin 5, i < j ∧ S = {i,j} := by
  obtain ⟨i,j,hne,h⟩ := Finset.card_eq_two.mp hS
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i,j,hlt,h⟩
  · exact ⟨j,i,hlt,h.trans (by ext k; simp [or_comm])⟩

private theorem ordered_pair_unique {a b i j : Fin 5}
    (hab : a < b) (hij : i < j)
    (ha : a ∈ ({i,j} : Finset (Fin 5))) (hb : b ∈ ({i,j} : Finset (Fin 5))) :
    a = i ∧ b = j := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact False.elim (lt_irrefl _ hab)
  · exact ⟨rfl,rfl⟩
  · exact False.elim ((not_lt_of_ge hij.le) hab)
  · exact False.elim (lt_irrefl _ hab)

theorem five_fixed_missing_triple_internal_zero {A I : Labels 5}
    (hA : A.card = 3) (hI : I.card = 4) (hmiss : ¬ A ⊆ I) (l : ℕ) :
    ∃ F ∈ Lifts (4*l) (fiveLocalInput A l),
      (∀ b, lower (fiveAxis A) (F b)=0) ∧
      fiveRestrictedInternal (l+1) A I F = 0 := by
  obtain ⟨hc,hBsub,hB⟩ := five_four_missing_cards hA hI hmiss
  obtain ⟨i,j,hij,heA⟩ := card_two_ordered (A ∩ I) hc
  obtain ⟨k,m,hkm,heB⟩ := card_two_ordered Aᶜ hB
  have hi : i ∈ A := (Finset.mem_inter.mp (heA.symm ▸ Finset.mem_insert_self _ _)).1
  have hj : j ∈ A := (Finset.mem_inter.mp (heA.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hk : k ∉ A := Finset.mem_compl.mp (heB.symm ▸ Finset.mem_insert_self _ _)
  have hm : m ∉ A := Finset.mem_compl.mp (heB.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨F,hF,hV,hz1,hz2⟩ :=
    five_fixed_internal_pairs_zero hA hij hkm hi hj hk hm l
  refine ⟨F,hF,hV,?_⟩
  unfold fiveRestrictedInternal
  refine Finset.sum_eq_zero fun a haI => Finset.sum_eq_zero fun b hbI => ?_
  split_ifs with h
  · by_cases haA : a ∈ A
    · have hbA := h.2.mp haA
      have hpair := ordered_pair_unique h.1 hij
        (heA ▸ Finset.mem_inter.mpr ⟨haA,haI⟩)
        (heA ▸ Finset.mem_inter.mpr ⟨hbA,hbI⟩)
      rcases hpair with ⟨rfl,rfl⟩
      exact hz1
    · have hbA : b ∉ A := fun hb => haA (h.2.mpr hb)
      have hpair := ordered_pair_unique h.1 hkm
        (heB ▸ Finset.mem_compl.mpr haA) (heB ▸ Finset.mem_compl.mpr hbA)
      rcases hpair with ⟨rfl,rfl⟩
      exact hz2
  · rfl

end
end FQHEResearch.StaticD05.Sector
