import FQHEResearch.ChargedB09PathIndexed
import FQHEResearch.ChargedB09States

/-! Bind the exact row field of a contracted path to the original
occupied-row reader; no additional row-membership hypothesis is needed. -/
namespace FQHEResearch.ChargedB09

theorem occupied_mem_bit (k r j : ℕ) :
    j ∈ occupied k r ↔ j < 14+2*k ∧ r.testBit j = true := by
  unfold occupied
  rw [List.mem_filter]
  simp only [List.mem_range,beq_iff_eq,Nat.shiftRight_eq_div_pow,Nat.testBit_to_div_mod,
    decide_eq_true_eq]

theorem occupied_nodup (k r : ℕ) : (occupied k r).Nodup := by
  unfold occupied
  exact List.Pairwise.filter _ List.nodup_range

def selectedRow (k r : ℕ) (hlen : (occupied k r).length = 8) (i : Fin 8) : ℕ :=
  (occupied k r)[i.val]'(hlen.symm ▸ i.isLt)

theorem selectedRow_injective (k r : ℕ) (hlen : (occupied k r).length = 8) :
    Function.Injective (selectedRow k r hlen) := by
  intro i j he
  have hi : i.val < (occupied k r).length := hlen.symm ▸ i.isLt
  have hj : j.val < (occupied k r).length := hlen.symm ▸ j.isLt
  have hh : (occupied k r)[i.val]? = (occupied k r)[j.val]? := by
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    exact congrArg some he
  exact Fin.ext (List.getElem?_inj hi (occupied_nodup k r) hh)

theorem selectedRow_mem (k r : ℕ) (hlen : (occupied k r).length = 8) (i : Fin 8) :
    selectedRow k r hlen i ∈ occupied k r :=
  List.getElem_mem (hlen.symm ▸ i.isLt)

theorem selectedRow_has (k r : ℕ) (hlen : (occupied k r).length = 8)
    {j : ℕ} (hj : j ∈ occupied k r) :
    ∃ i : Fin 8, selectedRow k r hlen i = j := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hj
  exact ⟨⟨i,hlen ▸ hi⟩,he⟩

/-- For the actual selected row word of the contraction, every label
has a set bit at its row. The division here is precisely liftRows. -/
theorem labelledHalves_row_bit {k : ℕ} {es fs : List ℕ} {h j : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k fs j)
    (hd : p.term.1 &&& q.term.1 = 0)
    {u : TripleLabel} (hu : u ∈ p.labels ++ q.labels) :
    ((productTerm p.term q.term).1 / 65536).testBit u.row = true := by
  have hh := labelledHalves_contract_mask hp hq hd
  have hb : u.x < 8 ∧ u.y < 8 := by
    rcases List.mem_append.mp hu with hu|hu
    · have ht := labelledMinor_label_bounds hp u hu
      exact ⟨ht.1,ht.2.1⟩
    · have ht := labelledMinor_label_bounds hq u hu
      exact ⟨ht.1,ht.2.1⟩
  have hslot : u.encode.1.testBit (16+u.row) = true := by
    rw [label_encode_slots u hb.1 hb.2,slot_test _ _ _ _ hb.1 hb.2]
    simp
  have hm : u.encode.1 ∈ pathMasks p ++ pathMasks q := by
    simp only [pathMasks,← List.map_append]
    exact List.mem_map.mpr ⟨u,hu,rfl⟩
  have ht := (clean_sum_testBit _ hh.1 (16+u.row)).mpr ⟨u.encode.1,hm,hslot⟩
  rw [← hh.2.1] at ht
  change ((productTerm p.term q.term).1 / 2^16).testBit u.row = true
  rw [Nat.testBit_div_two_pow,Nat.add_comm]
  exact ht

theorem labelledHalves_selectedRows {k : ℕ} {es fs : List ℕ} {h j : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k fs j) (hd : p.term.1 &&& q.term.1 = 0)
    (r : ℕ) (hr : (productTerm p.term q.term).1 / 65536 = r)
    (hlen : (occupied k r).length = 8) :
    ∀ u ∈ p.labels ++ q.labels, ∃ i : Fin 8, selectedRow k r hlen i = u.row := by
  intro u hu
  apply selectedRow_has
  apply (occupied_mem_bit k r u.row).mpr
  refine ⟨?_,?_⟩
  · rcases List.mem_append.mp hu with hu|hu
    · exact (labelledMinor_label_bounds hp u hu).2.2.1
    · exact (labelledMinor_label_bounds hq u hu).2.2.1
  · rw [← hr]
    exact labelledHalves_row_bit hp hq hd hu

/-- Direct connection from actual contracted halves and the row word
used by liftRows to the unique physical row-index assignment. -/
theorem labelledHalves_selectedPerm {k : ℕ} {es fs : List ℕ} {h j : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k fs j) (hd : p.term.1 &&& q.term.1 = 0)
    (he : es.length + fs.length = 8)
    (r : ℕ) (hr : (productTerm p.term q.term).1 / 65536 = r)
    (hlen : (occupied k r).length = 8) :
    ∃ v : ThreePerm, ∀ i : Fin 8,
      tripleMask (selectedRow k r hlen) (permAssignments v) i =
        (indexedLabel (p.labels ++ q.labels)
          (by rw [List.length_append,labelledMinor_length hp,labelledMinor_length hq]; exact he)
          i).encode.1 :=
  labelledHalves_uniquePerm hp hq he hd (selectedRow k r hlen)
    (selectedRow_injective k r hlen) (labelledHalves_selectedRows hp hq hd r hr hlen)

end FQHEResearch.ChargedB09
