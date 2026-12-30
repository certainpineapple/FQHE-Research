import FQHEResearch.JainA08Occupation

/-! Paper I, §28. Binary occupation numbers, counted recursively
by presence or absence of the last orbital. Here m is the number
of orbitals, one more than the flux. -/

namespace FQHEResearch.JainA09Subsets
open Finset

def states (m k t : ℕ) : Finset (Finset ℕ) :=
  ((range m).powersetCard k).filter fun s => ∑ i ∈ s, i = t

theorem states_iff (s : Finset ℕ) (m k t : ℕ) :
    s ∈ states m k t ↔ s ⊆ range m ∧ s.card = k ∧ ∑ i ∈ s, i = t := by
  rw [states,mem_filter,mem_powersetCard,and_assoc]

def count : ℕ → ℕ → ℕ → ℕ
  | _, 0, t => if t = 0 then 1 else 0
  | 0, _+1, _ => 0
  | m+1, k+1, t => count m (k+1) t + if m ≤ t then count m k (t-m) else 0

theorem partition (m k t : ℕ) : states (m+1) (k+1) t = states m (k+1) t ∪
    (if m ≤ t then (states m k (t-m)).image (insert m) else ∅) := by
  ext s
  rw [states_iff,range_add_one,mem_union,states_iff]
  constructor
  · rintro ⟨hs,hc,ht⟩
    by_cases h : m ∈ s
    · have he := sum_erase_add _ (fun i => i) h
      dsimp only at he
      have hm : m ≤ t := by omega
      right
      rw [if_pos hm]
      refine mem_image.mpr ⟨s.erase m,(states_iff _ _ _ _).mpr ⟨?_,?_,?_⟩,insert_erase h⟩
      · intro a ha
        exact (mem_insert.mp (hs (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
      · rw [card_erase_of_mem h,hc,Nat.add_sub_cancel]
      · omega
    · left
      exact ⟨fun a ha => (mem_insert.mp (hs ha)).resolve_left (fun e => h (e ▸ ha)),hc,ht⟩
  · rintro (⟨hs,hc,ht⟩ | hs)
    · exact ⟨hs.trans (subset_insert _ _),hc,ht⟩
    split at hs
    · rename_i hm
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      obtain ⟨hu,hc,he⟩ := (states_iff _ _ _ _).mp hu
      have hn : m ∉ u := fun h => Nat.lt_irrefl m (mem_range.mp (hu h))
      rw [card_insert_of_not_mem hn,sum_insert hn]
      exact ⟨insert_subset_insert m hu,by omega,by omega⟩
    · simp at hs

theorem state_base (m t : ℕ) : (states m 0 t).card = count m 0 t := by
  by_cases ht : t = 0
  · rw [ht,show states m 0 0 = {∅} by ext; simp [states_iff]; aesop]
    simp [count]
  · have he : states m 0 t = ∅ := by
      ext s
      simp only [states_iff,card_eq_zero,not_mem_empty,iff_false]
      rintro ⟨_,rfl,h⟩
      exact ht (by simpa using h.symm)
    rw [he,count,if_neg ht,card_empty]

theorem state_count (m k t : ℕ) : (states m k t).card = count m k t := by
  induction m generalizing k t with
  | zero =>
    cases k with
    | zero => exact state_base _ _
    | succ k =>
      have he : states 0 (k+1) t = ∅ := by
        ext s
        simp only [states_iff,range_zero,subset_empty,not_mem_empty,iff_false]
        rintro ⟨rfl,h,_⟩
        simp at h
      rw [he,count,card_empty]
  | succ m ih =>
    cases k with
    | zero => exact state_base _ _
    | succ k =>
      rw [partition,count,card_union_of_disjoint,ih]
      · split
        · rw [card_image_of_injOn,ih]
          intro s hs u hu h
          have hn : m ∉ s := fun hx =>
            Nat.lt_irrefl m (mem_range.mp (((states_iff _ _ _ _).mp hs).1 hx))
          have hn' : m ∉ u := fun hx =>
            Nat.lt_irrefl m (mem_range.mp (((states_iff _ _ _ _).mp hu).1 hx))
          simpa [erase_insert hn,erase_insert hn'] using congrArg (fun s : Finset ℕ => s.erase m) h
        · simp
      · split
        · refine disjoint_left.mpr ?_
          intro s hs hu
          obtain ⟨u,_,rfl⟩ := mem_image.mp hu
          exact Nat.lt_irrefl m (mem_range.mp (((states_iff _ _ _ _).mp hs).1 (mem_insert_self _ _)))
        · simp

end FQHEResearch.JainA09Subsets
