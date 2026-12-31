import FQHEResearch.ChargedB09PhysicalSum

namespace FQHEResearch.ChargedB09

theorem slotBits_fields_unique {a b c d e f : ℕ}
    (ha : a < 8) (hb : b < 8) (hd : d < 8) (he : e < 8)
    (hm : slotBits a b c = slotBits d e f) : a=d ∧ b=e ∧ c=f := by
  have hbit (i : ℕ) (hi : i=a ∨ i=8+b ∨ i=16+c) :
      i=d ∨ i=8+e ∨ i=16+f := by
    have ht : (slotBits a b c).testBit i = true := by
      rw [slot_test _ _ _ _ ha hb,decide_eq_true_eq]
      exact hi
    rw [hm,slot_test _ _ _ _ hd he,decide_eq_true_eq] at ht
    exact ht
  have hx := hbit a (Or.inl rfl)
  have hy := hbit (8+b) (Or.inr (Or.inl rfl))
  have hz := hbit (16+c) (Or.inr (Or.inr rfl))
  refine ⟨?_,?_,?_⟩ <;> omega

theorem column_label_eq_perm {k : ℕ} {R : Fin 8 → ℕ} {v : ThreePerm} {i : Fin 8}
    {e : ℕ} {high : Bool} {u : TripleLabel}
    (hu : u ∈ labelledColumn k e high)
    (hm : u.encode.1 = tripleMask R (permAssignments v) i) :
    u = literalTripleLabel k R v i := by
  obtain ⟨_,hx,hy,_,hc,_⟩ := labelledColumn_spec hu
  rw [label_encode_slots u hx hy] at hm
  have hfields := slotBits_fields_unique hx hy (v.1 i).isLt (v.2.1 i).isLt hm
  obtain ⟨h₁,h₂,h₃⟩ := hfields
  rcases u with ⟨x,y,row,c⟩
  change x = (v.1 i).val at h₁
  change y = (v.2.1 i).val at h₂
  change row = R (v.2.2 i) at h₃
  change c = coeff (level k row) (orbit row) (x+y) at hc
  subst x
  subst y
  subst row
  subst c
  rfl

theorem LocalChoices.inOrder {k : ℕ} {es : List ℕ} {h : ℕ} {l : List TripleLabel}
    (hl : LocalChoices k es h l) :
    LocalInOrder k es l.reverse := by
  induction hl with
  | nil => trivial
  | @low e es h l u prev entry ih =>
    have hr : u.row < 10 := (labelledColumn_spec entry).1
    have hn : ¬ 10 ≤ u.row := by omega
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,LocalInOrder]
    exact ⟨by simpa only [hn,decide_false] using entry,ih⟩
  | @high e es h l u prev entry ih =>
    have hr : 10 ≤ u.row ∧ u.row < 14+2*k := (labelledColumn_spec entry).1
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,LocalInOrder]
    exact ⟨by simpa only [hr.1,decide_true] using entry,ih⟩

/-- In chronological order, a label mask fixes both row and two
Vandermonde powers. The actual nonzero column spec fixes its coefficient. -/
theorem localInOrder_recover_labels (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm)
    (e : Fin 8 → Fin 18) (is : List (Fin 8)) (l : List TripleLabel)
    (hl : LocalInOrder k (is.map (fun i => (e i).val)) l)
    (hm : l.map (fun u => u.encode.1) = permMasks R v is) :
    l = permLabels k R v is := by
  induction is generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons u us => exact False.elim hl
  | cons i is ih =>
    cases l with
    | nil => exact False.elim hl
    | cons u us =>
      obtain ⟨hu,ht⟩ := hl
      have he : u.encode.1 :: (us.map (fun u => u.encode.1)) =
          tripleMask R (permAssignments v) i :: permMasks R v is := hm
      obtain ⟨huMask,htMask⟩ := List.cons.inj he
      have hu' := column_label_eq_perm hu huMask
      have ht' := ih us ht htMask
      change u::us = literalTripleLabel k R v i :: permLabels k R v is
      rw [hu',ht']

theorem localInOrder_perm_nonzero (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm)
    (e : Fin 8 → Fin 18) (is : List (Fin 8))
    (hl : LocalInOrder k (is.map (fun i => (e i).val)) (permLabels k R v is)) :
    ∀ i ∈ is, literalRows k R (v.2.2 i)
      (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i) ≠ 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hu,ht⟩ := hl
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a
      have hs := (labelledColumn_spec hu).1
      exact (literalTripleLabel_column_iff k R v e i _ hs).mp hu
    · exact ih ht a h

theorem indexed_mask_list (R : Fin 8 → ℕ) (v : ThreePerm)
    (l : List TripleLabel) (hlen : l.length = 8)
    (hm : ∀ i : Fin 8, tripleMask R (permAssignments v) i = (indexedLabel l hlen i).encode.1) :
    l.map (fun u => u.encode.1) = List.ofFn (tripleMask R (permAssignments v)) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    have hi' : i < 8 := by simpa [hlen] using hi
    simpa only [List.getElem_map,List.getElem_ofFn,indexedLabel] using (hm ⟨i,hi'⟩).symm

def physicalFromEval (v : ThreePerm) : ThreePerm :=
  (tailReverse.symm.trans v.1,tailReverse.symm.trans v.2.1,tailReverse.symm.trans v.2.2)

theorem permMasks_physicalFromEval (R : Fin 8 → ℕ) (v : ThreePerm) :
    permMasks R (physicalFromEval v) joinedIndices =
      List.ofFn (tripleMask R (permAssignments v)) := by
  rw [permMasks,joinedIndices_tailReverse,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [tripleMask,permAssignments,physicalFromEval,Equiv.trans_apply]

/-- Every selected retained pair is one genuine nonzero physical term;
the original half high counts are recovered, not selected afterwards. -/
theorem retained_selectedPerm (k r : ℕ) (hlen : (occupied k r).length = 8)
    (e : Fin 8 → Fin 18) (h j : ℕ) {p q : LabelledPath}
    (hp : p ∈ labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h)
    (hq : q ∈ labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j)
    (hd : p.term.1 &&& q.term.1 = 0)
    (hr : (productTerm p.term q.term).1 / 65536 = r) :
    ∃ v : ThreePerm, physicalNonzero k (selectedRow k r hlen) e v ∧
      halfHighA k (selectedRow k r hlen) v = h ∧
      halfHighB k (selectedRow k r hlen) v = j ∧
      p.labels = permLabels k (selectedRow k r hlen) v halfIndicesA.reverse ∧
      q.labels = permLabels k (selectedRow k r hlen) v halfIndicesB.reverse := by
  let R := selectedRow k r hlen
  have hlength : (halfIndicesA.map (fun i => (e i).val)).length +
      (halfIndicesB.map (fun i => (e i).val)).length = 8 := by
    simp [halfIndicesA,halfIndicesB]
  obtain ⟨w,hw⟩ := labelledHalves_selectedPerm hp hq hd hlength r hr hlen
  let v := physicalFromEval w
  have hlen' : (p.labels++q.labels).length = 8 := by
    rwa [List.length_append,labelledMinor_length hp,labelledMinor_length hq]
  have hmask := indexed_mask_list R w (p.labels++q.labels) hlen' hw
  rw [← permMasks_physicalFromEval R w] at hmask
  change (p.labels++q.labels).map (fun u => u.encode.1) = permMasks R v joinedIndices at hmask
  have hs : p.labels.map (fun u => u.encode.1) ++ q.labels.map (fun u => u.encode.1) =
      permMasks R v halfIndicesA.reverse ++ permMasks R v halfIndicesB.reverse := by
    simpa only [List.map_append,permMasks,joinedIndices] using hmask
  have hpLen : (p.labels.map (fun u => u.encode.1)).length =
      (permMasks R v halfIndicesA.reverse).length := by
    rw [List.length_map,labelledMinor_length hp,permMasks,List.length_map,List.length_map,List.length_reverse]
  obtain ⟨hpm,hqm⟩ := List.append_inj hs hpLen
  have hpm' : p.labels.reverse.map (fun u => u.encode.1) =
      permMasks R v halfIndicesA := by
    have he := congrArg List.reverse hpm
    simpa only [permMasks,List.map_reverse,List.reverse_reverse] using he
  have hqm' : q.labels.reverse.map (fun u => u.encode.1) =
      permMasks R v halfIndicesB := by
    have he := congrArg List.reverse hqm
    simpa only [permMasks,List.map_reverse,List.reverse_reverse] using he
  have hpLocal := labelledMinor_localChoices hp
  have hqLocal := labelledMinor_localChoices hq
  have hpl := localInOrder_recover_labels k R v e halfIndicesA p.labels.reverse hpLocal.inOrder hpm'
  have hql := localInOrder_recover_labels k R v e halfIndicesB q.labels.reverse hqLocal.inOrder hqm'
  have hpa : LocalInOrder k (halfIndicesA.map (fun i => (e i).val)) (permLabels k R v halfIndicesA) := by
    rw [← hpl]
    exact hpLocal.inOrder
  have hqa : LocalInOrder k (halfIndicesB.map (fun i => (e i).val)) (permLabels k R v halfIndicesB) := by
    rw [← hql]
    exact hqLocal.inOrder
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · intro i
    have hi : i ∈ halfIndicesA ∨ i ∈ halfIndicesB := by fin_cases i <;> decide +kernel
    rcases hi with hi|hi
    · exact localInOrder_perm_nonzero k R v e _ hpa i hi
    · exact localInOrder_perm_nonzero k R v e _ hqa i hi
  · unfold halfHighA highCount
    rw [← hpl,List.filter_reverse,List.length_reverse]
    exact hpLocal.high_count
  · unfold halfHighB highCount
    rw [← hql,List.filter_reverse,List.length_reverse]
    exact hqLocal.high_count
  · have he := congrArg List.reverse hpl
    simpa only [permLabels,List.map_reverse,List.reverse_reverse] using he
  · have he := congrArg List.reverse hql
    simpa only [permLabels,List.map_reverse,List.reverse_reverse] using he

end FQHEResearch.ChargedB09
