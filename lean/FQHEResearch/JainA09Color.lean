import FQHEResearch.JainA01OriginalHamiltonian

/-! Paper I, §28. Every choice of three slots for the coordinates
equal to zero has exactly 36 labelled permutations. -/

namespace FQHEResearch.JainA09Color
open FQHEResearch.JainA01OriginalHamiltonian
open Finset

abbrev Slots := Finset (Fin 6)
def left : Slots := {0,1,2}
def right : Slots := {3,4,5}

def mask (σ : Equiv.Perm (Fin 6)) := left.map σ.symm.toEmbedding

theorem mask_mem (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    i ∈ mask σ ↔ σ i ∈ left := by
  rw [mask,mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa using hj
  · exact fun h => ⟨_,h,σ.symm_apply_apply i⟩

theorem relabel (A B : Slots) (h : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin 6), ∀ i, τ i ∈ A ↔ i ∈ B := by
  let e : ↥B ≃ ↥A := Fintype.equivOfCardEq (by simp [h])
  let d : {i // i ∉ B} ≃ {i // i ∉ A} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,h])
  refine ⟨(partitionS B).trans ((Equiv.sumCongr e d).trans (partitionS A).symm),?_⟩
  intro i
  by_cases hi : i ∈ B
  · change Sum.elim Subtype.val Subtype.val
      (Equiv.sumCongr e d (partitionS B i)) ∈ A ↔ _
    simp [partitionS,hi]
  · change Sum.elim Subtype.val Subtype.val
      (Equiv.sumCongr e d (partitionS B i)) ∈ A ↔ _
    simp [partitionS,hi]
    exact (d ⟨i,hi⟩).prop

def number (A : Slots) : ℕ := ∑ σ : Equiv.Perm (Fin 6), if mask σ = A then 1 else 0

theorem equal_count (A B : Slots) (h : A.card = B.card) : number A = number B := by
  obtain ⟨τ,hτ⟩ := relabel A B h
  unfold number
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  apply sum_congr rfl
  intro σ _
  have he : mask σ = A ↔ mask (σ*τ) = B := by
    rw [Finset.ext_iff,Finset.ext_iff]
    simp only [mask_mem,Equiv.Perm.mul_apply]
    exact ⟨fun h i => (h (τ i)).trans (hτ i),fun h i => by
      obtain ⟨j,rfl⟩ := τ.surjective i
      exact (h j).trans (hτ j).symm⟩
  exact if_congr he rfl rfl

theorem count_triple (A : Slots) (h : A.card = 3) : number A = 36 := by
  let U := (univ : Slots).powersetCard 3
  have hh : ∑ B ∈ U, number B = 720 := by
    unfold number
    rw [sum_comm]
    have hm (σ : Equiv.Perm (Fin 6)) : mask σ ∈ U :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [mask,card_map]; decide⟩
    simp only [sum_ite_eq,hm,if_true,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin]
    rfl
  have hu : U.card = 20 := by unfold U; rw [card_powersetCard,card_univ,Fintype.card_fin]; decide
  have he : ∑ B ∈ U, number B = ∑ _B ∈ U, number A := by
    exact sum_congr rfl fun B hB => equal_count B A ((mem_powersetCard.mp hB).2.trans h.symm)
  rw [he,sum_const,hu,smul_eq_mul] at hh
  omega

end FQHEResearch.JainA09Color
