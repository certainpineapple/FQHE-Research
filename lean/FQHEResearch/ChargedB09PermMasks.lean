import FQHEResearch.ChargedB09SelectedRows

namespace FQHEResearch.ChargedB09

/-- Physical exponents are e0,...,e7. The sparse minors are supplied the
first half in reverse and the second half forward, exactly as Probe. -/
def halfIndicesA : List (Fin 8) := [3,2,1,0]
def halfIndicesB : List (Fin 8) := [4,5,6,7]
def joinedIndices : List (Fin 8) := halfIndicesA.reverse ++ halfIndicesB.reverse

theorem joinedIndices_nodup : joinedIndices.Nodup := by decide +kernel
theorem joinedIndices_all (i : Fin 8) : i ∈ joinedIndices := by
  fin_cases i <;> decide +kernel

theorem joinedIndices_tailReverse : joinedIndices = List.ofFn tailReverse := by decide +kernel

def permMasks (R : Fin 8 → ℕ) (v : ThreePerm) (is : List (Fin 8)) : List ℕ :=
  is.map (tripleMask R (permAssignments v))

theorem permMasks_clean {R : Fin 8 → ℕ} (hR : Function.Injective R)
    (v : ThreePerm) (is : List (Fin 8)) (hn : is.Nodup) :
    Clean (permMasks R v is) := by
  have hd : DisjointAssignment R (permAssignments v) :=
    (disjoint_assignment_iff hR _).mpr ⟨v.1.injective,v.2.1.injective,v.2.2.injective⟩
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    change Clean (tripleMask R (permAssignments v) i :: permMasks R v is)
    rw [Clean]
    refine ⟨?_,ih ht⟩
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact hd i j (fun h => hi (h.symm ▸ hj))

theorem permMasks_bit {R : Fin 8 → ℕ} (hR : Function.Injective R)
    (v : ThreePerm) (is : List (Fin 8)) (hn : is.Nodup)
    (ha : ∀ i : Fin 8, i ∈ is) (j : ℕ) :
    (permMasks R v is).sum.testBit j = true ↔
      j < 16 ∨ ∃ i : Fin 8, j = 16+R i := by
  rw [clean_sum_testBit _ (permMasks_clean hR v is hn)]
  constructor
  · rintro ⟨m,hm,ht⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    change (slotBits (v.1 i).val (v.2.1 i).val (R (v.2.2 i))).testBit j = true at ht
    rw [slot_test _ _ _ _ (v.1 i).isLt (v.2.1 i).isLt,decide_eq_true_eq] at ht
    rcases ht with h|h|h
    · exact Or.inl (by have := (v.1 i).isLt; omega)
    · exact Or.inl (by have := (v.2.1 i).isLt; omega)
    · exact Or.inr ⟨v.2.2 i,h⟩
  · intro h
    have hex : ∃ i : Fin 8,
        j = (v.1 i).val ∨ j = 8+(v.2.1 i).val ∨ j = 16+R (v.2.2 i) := by
      rcases h with h|⟨i,hi⟩
      · by_cases h8 : j < 8
        · obtain ⟨i,hi⟩ := v.1.surjective ⟨j,h8⟩
          exact ⟨i,Or.inl (congrArg Fin.val hi).symm⟩
        · obtain ⟨i,hi⟩ := v.2.1.surjective ⟨j-8,by omega⟩
          have he := congrArg Fin.val hi
          exact ⟨i,Or.inr (Or.inl (by change (v.2.1 i).val = j-8 at he; omega))⟩
      · obtain ⟨a,ha'⟩ := v.2.2.surjective i
        exact ⟨a,Or.inr (Or.inr (by rw [ha']; exact hi))⟩
    obtain ⟨i,hi⟩ := hex
    refine ⟨tripleMask R (permAssignments v) i,List.mem_map.mpr ⟨i,ha i,rfl⟩,?_⟩
    change (slotBits (v.1 i).val (v.2.1 i).val (R (v.2.2 i))).testBit j = true
    rw [slot_test _ _ _ _ (v.1 i).isLt (v.2.1 i).isLt,decide_eq_true_eq]
    exact hi

/-- Exact low sixteen bits (both complete Vandermonde permutations). -/
theorem permMasks_low16 {R : Fin 8 → ℕ} (hR : Function.Injective R)
    (v : ThreePerm) (is : List (Fin 8)) (hn : is.Nodup) (ha : ∀ i : Fin 8, i ∈ is) :
    (permMasks R v is).sum % 65536 = 65535 := by
  apply Nat.eq_of_testBit_eq
  intro j
  change ((permMasks R v is).sum % 2^16).testBit j = (2^16-1).testBit j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 16
  · have ht := (permMasks_bit hR v is hn ha j).mpr (Or.inl hj)
    simp [hj,ht]
  · simp [hj]

/-- Exact selected physical row key, including absent high bits. The
range guard is precisely the one already used by original valid. -/
theorem permMasks_rowWord (k r : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (v : ThreePerm) (is : List (Fin 8))
    (hn : is.Nodup) (ha : ∀ i : Fin 8, i ∈ is) :
    (permMasks (selectedRow k r hlen) v is).sum / 65536 = r := by
  apply Nat.eq_of_testBit_eq
  intro j
  change ((permMasks (selectedRow k r hlen) v is).sum / 2^16).testBit j = r.testBit j
  rw [Nat.testBit_div_two_pow]
  apply Bool.eq_iff_iff.mpr
  rw [permMasks_bit (selectedRow_injective k r hlen) v is hn ha]
  constructor
  · rintro (h|⟨i,hi⟩)
    · omega
    · have he : selectedRow k r hlen i = j := by omega
      rw [← he]
      exact ((occupied_mem_bit k r _).mp (selectedRow_mem k r hlen i)).2
  · intro ht
    have hb : j < 14+2*k := by
      by_contra! h
      have hz := Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) h))
      rw [ht] at hz
      contradiction
    obtain ⟨i,hi⟩ := selectedRow_has k r hlen ((occupied_mem_bit k r j).mpr ⟨hb,ht⟩)
    exact Or.inr ⟨i,by omega⟩

end FQHEResearch.ChargedB09
