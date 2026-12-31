import FQHEResearch.ChargedB09SparsePairSum

namespace FQHEResearch.ChargedB09

set_option maxRecDepth 4096

private theorem sum_of_guarded_equiv {α β R : Type*}
    [Fintype β] [AddCommMonoid R] (s : Finset α) (p : α → Prop)
    (q : β → Prop) [DecidablePred q] (f : α → R) (g : β → R)
    (hs : ∀ a, a ∈ s ↔ p a) (E : {a // p a} ≃ {b // q b})
    (hv : ∀ a : {a // p a}, f a.val = g (E a).val) :
    (∑ a ∈ s, f a) = ∑ b ∈ Finset.univ.filter q, g b := by
  classical
  let mk (a : α) (ha : a ∈ s) : {a // p a} := ⟨a,(hs a).mp ha⟩
  refine Finset.sum_bij (fun a ha => (E (mk a ha)).val) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(E (mk a ha)).property⟩
  · intro a ha b hb h
    have he : E (mk a ha) = E (mk b hb) := Subtype.ext h
    exact congrArg Subtype.val (E.injective he)
  · intro v hv
    let w : {b // q b} := ⟨v,(Finset.mem_filter.mp hv).2⟩
    let a := E.symm w
    have ha : a.val ∈ s := (hs a.val).mpr a.property
    refine ⟨a.val,ha,?_⟩
    change (E (mk a.val ha)).val = v
    have he : mk a.val ha = a := Subtype.ext rfl
    rw [he,E.apply_symm_apply]
  · intro a ha
    exact hv (mk a ha)

/-- The exact original sparse block evaluated by the selected row
reader equals the corresponding physical determinant coefficient with
the two original high counts. The sum is a bijection of actual
nonzero terms, not a numerical coincidence. -/
theorem block_physicalCoeff (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (hb : 14+2*k ≤ 22) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r)
      (block k (halfIndicesA.map (fun i => (e i).val))
        (halfIndicesB.map (fun i => (e i).val)) h j) =
    physicalBlockCoeff k h j (selectedRow k r hlen) e := by
  classical
  rw [block_selected_pair_finset,physicalBlockCoeff,← Finset.sum_filter]
  let p : LabelledPath × LabelledPath → Prop := fun pq =>
    pq.1 ∈ labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h ∧
    pq.2 ∈ labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j ∧
    pq.1.term.1 &&& pq.2.term.1 = 0 ∧
    pq.2.term.1 % 65536 == 65535 - pq.1.term.1 % 65536 ∧
    (productTerm pq.1.term pq.2.term).1 / 65536 = r
  let q : ThreePerm → Prop := fun v =>
    physicalNonzero k (selectedRow k r hlen) e v ∧
    halfHighA k (selectedRow k r hlen) v = h ∧
    halfHighB k (selectedRow k r hlen) v = j
  have hs (pq : LabelledPath × LabelledPath) :
      pq ∈ selectedPairFinset k r h j e ↔ p pq :=
    (selectedPairFinset_mem k r h j e pq).trans (selectedPathPairs_mem k r h j e pq)
  let E : {pq // p pq} ≃ {v // q v} := summandEquiv k r h j hlen hr e
  have hv (pq : {pq // p pq}) :
      pairValue pq.val = physicalSummand k (selectedRow k r hlen) e (E pq).val :=
    summandEquiv_value k r h j hlen hr hb e pq
  exact sum_of_guarded_equiv (selectedPairFinset k r h j e) p q
    pairValue (physicalSummand k (selectedRow k r hlen) e) hs E hv

end FQHEResearch.ChargedB09
