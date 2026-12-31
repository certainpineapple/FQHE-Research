import FQHEResearch.StaticD05FivePacketSigned
import FQHEResearch.StaticD05LowestNull

/-! A four-particle subset which misses a member of the triple has
exactly two disjoint internal pairs. Both can be eliminated on one
actual lift of the signed packet, not on independent lifts. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

theorem five_signed_packet_dvd {A : Finset (Fin 5)} {e : Fin 5 × Fin 5}
    (he : e ∈ fiveInternal A) (l n : ℕ) :
    (X e.2 - X e.1 : P 5)^l ∣ fiveSignedPacket A l n := by
  unfold fiveSignedPacket fivePacket fiveOccupied
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (five_packet_base_dvd he l) _) _) _

theorem five_four_missing_cards {A I : Finset (Fin 5)}
    (hA : A.card = 3) (hI : I.card = 4) (hmiss : ¬ A ⊆ I) :
    (A ∩ I).card = 2 ∧ Aᶜ ⊆ I ∧ (Aᶜ).card = 2 := by
  have hu : (A ∪ I).card ≤ 5 := by simpa using Finset.card_le_univ (A ∪ I)
  have hc := Finset.card_union_add_card_inter A I
  have hi : (A ∩ I).card ≤ A.card :=
    Finset.card_le_card Finset.inter_subset_left
  have hlt : (A ∩ I).card < 3 := by
    by_contra! hn
    have he : A ∩ I = A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub : A ∩ I ⊆ I := Finset.inter_subset_right
    rw [he] at hsub
    exact hmiss hsub
  have he : A ∪ I = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      have hh : (A ∪ I).card = 5 := by omega
      simp [hh])
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    have ht : i ∈ A ∪ I := he.symm ▸ Finset.mem_univ i
    exact (Finset.mem_union.mp ht).resolve_left (Finset.mem_compl.mp hi)
  · rw [Finset.card_compl,hA] <;> norm_num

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
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | exact ⟨rfl,rfl⟩ | omega

namespace Sector

def fiveRestrictedInternal (p : ℕ) (A I : Labels 5) (F : Wave 5) :=
  ∑ i ∈ I, ∑ j ∈ I, if i < j ∧ (i ∈ A ↔ j ∈ A) then contact i j p F else 0

def fiveRestrictedCross (p : ℕ) (A I : Labels 5) (F : Wave 5) :=
  ∑ i ∈ I, ∑ j ∈ I, if i < j ∧ ¬ (i ∈ A ↔ j ∈ A) then contact i j p F else 0

theorem five_restricted_split (p : ℕ) (A I : Labels 5) (F : Wave 5) :
    restricted p I F = fiveRestrictedInternal p A I F + fiveRestrictedCross p A I F := by
  unfold restricted fiveRestrictedInternal fiveRestrictedCross
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> by_cases h' : i ∈ A ↔ j ∈ A <;> simp [h,h']

theorem five_missing_triple_internal_zero {A I : Labels 5}
    (hA : A.card = 3) (hI : I.card = 4) (hmiss : ¬ A ⊆ I) (l n : ℕ) :
    ∃ F ∈ Lifts (n+4*l) (fiveSignedPacket A l n),
      fiveRestrictedInternal (l+1) A I F = 0 := by
  obtain ⟨hc,hBsub,hB⟩ := five_four_missing_cards hA hI hmiss
  obtain ⟨i,j,hij,heA⟩ := card_two_ordered (A ∩ I) hc
  obtain ⟨k,m,hkm,heB⟩ := card_two_ordered Aᶜ hB
  have hi : i ∈ A := (Finset.mem_inter.mp (heA.symm ▸ Finset.mem_insert_self _ _)).1
  have hj : j ∈ A := (Finset.mem_inter.mp (heA.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hk : k ∉ A := Finset.mem_compl.mp (heB.symm ▸ Finset.mem_insert_self _ _)
  have hm : m ∉ A := Finset.mem_compl.mp (heB.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha : Apart i j k m :=
    ⟨fun h => hk (h ▸ hi),fun h => hm (h ▸ hi),
      fun h => hk (h ▸ hj),fun h => hm (h ▸ hj)⟩
  have h1 : (i,j) ∈ fiveInternal A := by simp [fiveInternal,hij,hi,hj]
  have h2 : (k,m) ∈ fiveInternal A := by simp [fiveInternal,hkm,hk,hm]
  obtain ⟨F,hF,hz1,hz2⟩ := disjoint_zero
    (five_signed_packet_relative hA l n) hij.ne hkm.ne ha
    (five_signed_packet_dvd h1 l n) (five_signed_packet_dvd h2 l n)
  refine ⟨F,hF,?_⟩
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

theorem five_missing_triple_upper {A I : Labels 5}
    (hA : A.card = 3) (hI : I.card = 4) (hmiss : ¬ A ⊆ I) (l n : ℕ) :
    ∃ F ∈ Lifts (n+4*l) (fiveSignedPacket A l n),
      eliminated (l+1) (n+4*l) (fiveSignedPacket A l n) I ≤
        fiveRestrictedCross (l+1) A I F := by
  obtain ⟨F,hF,hz⟩ := five_missing_triple_internal_zero hA hI hmiss l n
  refine ⟨F,hF,?_⟩
  have hle := StaticD03.minimum_le
    (q := restricted (l+1) I) (fun G _ => restricted_nonneg (l+1) I G) hF
  change eliminated (l+1) (n+4*l) (fiveSignedPacket A l n) I ≤ restricted (l+1) I F at hle
  rwa [five_restricted_split (l+1) A I F,hz,zero_add] at hle

end Sector
end
end FQHEResearch.StaticD05
