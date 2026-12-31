import FQHEResearch.StaticD07Subsets
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-! Count unordered internal pairs by the swap involution on ordered
off-diagonal pairs. No enumeration of finite subsets. -/
namespace FQHEResearch.StaticD05
noncomputable section

private def withinFivePairs (S : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  S.offDiag.filter fun e => e.1 < e.2

private theorem withinFivePairs_card_twice (S : Finset (Fin 5)) :
    2 * (withinFivePairs S).card = S.card * S.card - S.card := by
  let T := S.offDiag.filter fun e => e.2 < e.1
  have hc : (withinFivePairs S).card = T.card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro e he
      simp only [withinFivePairs,Finset.mem_filter,Finset.mem_offDiag] at he
      rcases he with ⟨⟨h1,h2,hne⟩,hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2,h1,hne.symm⟩,hlt⟩
    · intro e he
      change e ∈ S.offDiag.filter (fun e => e.2 < e.1) at he
      simp only [Finset.mem_filter,Finset.mem_offDiag] at he
      rcases he with ⟨⟨h1,h2,hne⟩,hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2,h1,hne.symm⟩,hlt⟩
    · intro e he
      rfl
    · intro e he
      rfl
  have heq : S.offDiag.filter (fun e => ¬ e.1 < e.2) = T := by
    ext e
    change e ∈ S.offDiag.filter (fun e => ¬ e.1 < e.2) ↔
      e ∈ S.offDiag.filter (fun e => e.2 < e.1)
    simp only [Finset.mem_filter,Finset.mem_offDiag]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨h,lt_of_le_of_ne (le_of_not_gt hn) h.2.2.symm⟩
    · rintro ⟨h,hlt⟩
      exact ⟨h,not_lt_of_ge hlt.le⟩
  have hs := Finset.filter_card_add_filter_neg_card_eq_card
    (s := S.offDiag) (fun e => e.1 < e.2)
  rw [heq] at hs
  change (withinFivePairs S).card + T.card = S.offDiag.card at hs
  rw [Finset.offDiag_card] at hs
  omega

def fiveInternal (A : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ (e.1 ∈ A ↔ e.2 ∈ A)

private theorem five_internal_union (A : Finset (Fin 5)) :
    fiveInternal A = withinFivePairs A ∪ withinFivePairs Aᶜ := by
  ext e
  simp only [fiveInternal,withinFivePairs,Finset.mem_union,Finset.mem_filter,
    Finset.mem_univ,true_and,Finset.mem_offDiag,Finset.mem_compl]
  constructor
  · rintro ⟨hlt,hiff⟩
    by_cases hi : e.1 ∈ A
    · exact Or.inl ⟨⟨hi,hiff.mp hi,hlt.ne⟩,hlt⟩
    · exact Or.inr ⟨⟨hi,fun hj => hi (hiff.mpr hj),hlt.ne⟩,hlt⟩
  · rintro (⟨⟨hi,hj,_⟩,hlt⟩ | ⟨⟨hi,hj,_⟩,hlt⟩)
    · exact ⟨hlt,iff_of_true hi hj⟩
    · exact ⟨hlt,iff_of_false hi hj⟩

theorem five_internal_card : ∀ A : Finset (Fin 5), A.card = 3 →
    (fiveInternal A).card = 4 := by
  intro A hA
  have hB : (Aᶜ).card = 2 := by
    rw [Finset.card_compl,hA] <;> norm_num
  have ha := withinFivePairs_card_twice A
  have hb := withinFivePairs_card_twice Aᶜ
  rw [hA] at ha
  rw [hB] at hb
  have hd : Disjoint (withinFivePairs A) (withinFivePairs Aᶜ) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    simp only [withinFivePairs,Finset.mem_filter,Finset.mem_offDiag,
      Finset.mem_compl] at h1 h2
    exact h2.1.1 h1.1.1
  rw [five_internal_union,Finset.card_union_of_disjoint hd]
  omega

def fivePartitions : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun A => A.card = 3

theorem five_partition_card : fivePartitions.card = 10 := by
  have he : fivePartitions = (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
    ext A
    simp [fivePartitions]
  rw [he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] <;> norm_num [Nat.choose]

end
end FQHEResearch.StaticD05
