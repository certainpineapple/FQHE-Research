import FQHEResearch.ChargedB09BlockIdentity

namespace FQHEResearch.ChargedB09

private theorem count_true_eq_sum {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun a => if p a then (1:ℕ) else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h,ih,Nat.add_comm]

private theorem highCount_append (a b : List TripleLabel) :
    highCount (a++b) = highCount a + highCount b := by
  simp [highCount,List.filter_append]

private theorem highCount_reverse (a : List TripleLabel) :
    highCount a.reverse = highCount a := by
  simp [highCount,List.filter_reverse]

theorem selectedRow_list (k r : ℕ) (hlen : (occupied k r).length = 8) :
    List.ofFn (selectedRow k r hlen) = occupied k r := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp only [List.getElem_ofFn,selectedRow]

/-- The two half high counts add to the actual high count of the
selected occupied row word, independently of the three permutations. -/
theorem halfHigh_total (k r : ℕ) (hlen : (occupied k r).length = 8) (v : ThreePerm) :
    halfHighA k (selectedRow k r hlen) v + halfHighB k (selectedRow k r hlen) v =
      ((occupied k r).filter (fun a => decide (10 ≤ a))).length := by
  let R := selectedRow k r hlen
  have he : halfHighA k R v + halfHighB k R v =
      highCount (permLabels k R v joinedIndices) := by
    unfold halfHighA halfHighB joinedIndices permLabels
    rw [List.map_append,highCount_append,List.map_reverse,List.map_reverse,
      highCount_reverse,highCount_reverse]
  rw [show selectedRow k r hlen = R from rfl,he,highCount,count_true_eq_sum,
    permLabels,joinedIndices_tailReverse,List.map_ofFn,List.map_ofFn,Fin.sum_ofFn]
  have ht : (∑ i : Fin 8,
      if decide (10 ≤ (literalTripleLabel k R v (tailReverse i)).row) then (1:ℕ) else 0) =
      ∑ i : Fin 8, if decide (10 ≤ R i) then (1:ℕ) else 0 := by
    change (∑ i : Fin 8, if decide (10 ≤ R (v.2.2 (tailReverse i))) then (1:ℕ) else 0) = _
    rw [Equiv.sum_comp tailReverse (fun i => if decide (10 ≤ R (v.2.2 i)) then (1:ℕ) else 0),
      Equiv.sum_comp v.2.2 (fun i => if decide (10 ≤ R i) then (1:ℕ) else 0)]
  simp only [Function.comp_apply]
  rw [ht,count_true_eq_sum,← selectedRow_list k r hlen,List.map_ofFn,Fin.sum_ofFn]
  rfl

/-- The disjoint h split of the original readout counts each nonzero
physical term exactly once, at its unique first-half high count. -/
theorem physicalBlock_partition (k r total : ℕ) (hlen : (occupied k r).length = 8)
    (hh : ((occupied k r).filter (fun a => decide (10 ≤ a))).length = total)
    (e : Fin 8 → Fin 18) :
    ∑ i ∈ Finset.range (total+1),
      physicalBlockCoeff k i (total-i) (selectedRow k r hlen) e =
      literalCoeff (literalRows k (selectedRow k r hlen)) e := by
  classical
  rw [literalCoeff_nonzero_filter]
  unfold physicalBlockCoeff physicalNonzeroSummand
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let R := selectedRow k r hlen
  have ht := (halfHigh_total k r hlen v).trans hh
  change halfHighA k R v + halfHighB k R v = total at ht
  by_cases hn : physicalNonzero k R e v
  · rw [if_pos hn]
    rw [Finset.sum_eq_single (halfHighA k R v)]
    · have he : halfHighB k R v = total - halfHighA k R v := by omega
      rw [if_pos ⟨hn,rfl,he⟩]
    · intro i hi hne
      exact if_neg (fun h => hne h.2.1.symm)
    · intro hs
      exfalso
      apply hs
      exact Finset.mem_range.mpr (by omega)
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => hn h.1)

private theorem pairing_flatMap_sum {α : Type*} (l : List α) (f : α → List Term)
    (x : ℕ → ℂ) :
    pairing x (l.flatMap f) = (l.map fun i => pairing x (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,pairing_append,List.map_cons,List.sum_cons,ih]

private theorem sum_range_list (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp

/-- Exact original physical row/readout coefficient identity with the
total number of promoted rows. The legal row bound is the one already
needed for three-mask inversion parity; k≤4 suffices here. -/
theorem readout_physicalCoeff (k r total : ℕ)
    (hlen : (occupied k r).length = 8) (hr : r < 2^(14+2*k))
    (hb : 14+2*k ≤ 22)
    (hh : ((occupied k r).filter (fun a => decide (10 ≤ a))).length = total)
    (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r)
      (readout k total (halfIndicesA.map (fun i => (e i).val))
        (halfIndicesB.map (fun i => (e i).val))) =
      literalCoeff (literalRows k (selectedRow k r hlen)) e := by
  rw [readout,pairing_flatMap_sum,sum_range_list,← physicalBlock_partition k r total hlen hh e]
  apply Finset.sum_congr rfl
  intro i _
  exact block_physicalCoeff k r i (total-i) hlen hr hb e

end FQHEResearch.ChargedB09
