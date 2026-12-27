import FQHEResearch.JainA08SqueezeDefs
import Mathlib.Data.Finset.Max

/-! A constructive choice of the next squeeze. Pick the first surplus orbital
and the last preceding deficit. This avoids reordering even for fermions. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Squeeze

variable {n : ℕ} {fermion : Prop} {r a : Fin n → ℕ}

/-- Entries before j do not exceed their targets. All entries strictly
between i and j have already reached them. -/
structure Pair (r a : Fin n → ℕ) (i j : Fin n) : Prop where
  lt : i < j
  deficit : r i < a i
  surplus : a j < r j
  before : ∀ l, l < j → r l ≤ a l
  middle : ∀ l, i < l → l < j → a l ≤ r l

theorem Dominates.pair (hd : Dominates r a) (hne : r ≠ a) : ∃ i j, Pair r a i j := by
  have htot := hd.1
  rw [prefix_total, prefix_total] at htot
  let S := Finset.univ.filter fun j => a j < r j
  have hs : S.Nonempty := by
    by_contra hn
    have hle : ∀ j, r j ≤ a j :=
      fun j => le_of_not_gt fun hj => hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have he : ∃ j, r j ≠ a j := by
      by_contra h
      exact hne (funext fun j => Classical.byContradiction fun e => h ⟨j, e⟩)
    obtain ⟨j, hj⟩ := he
    exact (not_lt_of_ge htot.le) (Finset.sum_lt_sum (fun l _ => hle l)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hle j) hj⟩)
  let j := S.min' hs
  have hj : a j < r j := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hbefore (l) (hl : l < j) : r l ≤ a l := by
    apply le_of_not_gt
    intro h
    exact (not_le_of_gt hl) (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  let T := Finset.univ.filter fun l => l < j ∧ r l < a l
  have ht : T.Nonempty := by
    by_contra hn
    apply not_lt_of_ge (hd.2 (j.val + 1) j.isLt)
    unfold prefixSum
    apply Finset.sum_lt_sum
    · intro l _
      by_cases h : l.val < j.val + 1
      · rw [if_pos h, if_pos h]
        rcases (show l ≤ j by omega).eq_or_lt with e | hlj
        · exact e.symm ▸ hj.le
        · exact le_of_not_gt fun hlt =>
            hn ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hlt⟩⟩
      · simp [h]
    · exact ⟨j, Finset.mem_univ _, by simp [hj]⟩
  obtain ⟨hij, hi⟩ := (Finset.mem_filter.mp (T.max'_mem ht)).2
  refine ⟨T.max' ht, j, hij, hi, hj, hbefore, ?_⟩
  intro l hil hlj
  exact le_of_not_gt fun hlt => (not_le_of_gt hil)
    (T.le_max' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hlt⟩))

variable {i j : Fin n}

theorem Pair.legal (h : Pair r a i j) (hr : Legal fermion r) (ha : Legal fermion a) :
    Legal fermion (transfer r i j 1) := by
  let y := transfer r i j 1
  have hij := h.lt
  have hi := h.deficit
  have hj := h.surplus
  have cmp (l m : Fin n) (hlm : l < m) : y l ≤ y m ∧ (fermion → y l < y m) := by
    by_cases hc : l = i ∨ m = j
    · by_cases hright : j < m
      · have e : l = i := hc.resolve_right hright.ne'
        have h1 := ha.1 hij.le
        have h2 := hr.1 hright.le
        have hlt : y l < y m := by
          simp [y, transfer, e, (hij.trans hright).ne', hright.ne']
          omega
        exact ⟨hlt.le, fun _ => hlt⟩
      have hlj : l < j := by omega
      have him : i < m := by omega
      have hleft : y l ≤ a l := by
        by_cases e : l = i
        · simpa [y, transfer, e] using hi
        simpa [y, transfer, e, hlj.ne] using h.before l hlj
      have hright' : a m ≤ y m := by
        rcases (le_of_not_gt hright).eq_or_lt with e | hm
        · simp [y, transfer, e, hij.ne']
          omega
        simpa [y, transfer, him.ne', hm.ne] using h.middle m him hm
      exact ⟨hleft.trans ((ha.1 hlm.le).trans hright'),
        fun hf => lt_of_le_of_lt hleft (lt_of_lt_of_le (ha.2 hf hlm) hright')⟩
    · have hl : y l ≤ r l := by
        simp only [y, transfer, if_neg (show l ≠ i from fun e => hc (.inl e))]
        split
        · rename_i e
          rw [e]
          omega
        · exact le_rfl
      have hm : r m ≤ y m := by
        simp only [y, transfer, if_neg (show m ≠ j from fun e => hc (.inr e))]
        split
        · rename_i e
          rw [e]
          omega
        · exact le_rfl
      exact ⟨hl.trans ((hr.1 hlm.le).trans hm),
        fun hf => lt_of_le_of_lt hl (lt_of_lt_of_le (hr.2 hf hlm) hm)⟩
  constructor
  · intro l m hlm
    rcases hlm.eq_or_lt with e | hlt
    · rw [e]
    exact (cmp l m hlt).1
  · exact fun hf l m hlm => (cmp l m hlm).2 hf

end FQHEResearch.JainA08Squeeze
