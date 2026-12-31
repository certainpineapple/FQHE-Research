import FQHEResearch.ChargedB09PathForward

namespace FQHEResearch.ChargedB09

theorem permLabels_joined_injective (k : ℕ) (R : Fin 8 → ℕ)
    (hR : Function.Injective R) :
    Function.Injective (fun v : ThreePerm => permLabels k R v joinedIndices) := by
  intro v w he
  have he' : List.ofFn (fun i => literalTripleLabel k R v (tailReverse i)) =
      List.ofFn (fun i => literalTripleLabel k R w (tailReverse i)) := by
    simpa only [permLabels,joinedIndices_tailReverse,List.map_ofFn] using he
  have hf (i : Fin 8) : literalTripleLabel k R v i = literalTripleLabel k R w i := by
    obtain ⟨j,hj⟩ := tailReverse.surjective i
    have hh := congrArg (fun l : List TripleLabel => l[j.val]?) he'
    simp only [List.getElem?_ofFn,dif_pos j.isLt,Option.some.injEq] at hh
    simpa only [hj] using hh
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact Fin.ext (congrArg TripleLabel.x (hf i))
  · apply Prod.ext
    · apply Equiv.ext
      intro i
      exact Fin.ext (congrArg TripleLabel.y (hf i))
    · apply Equiv.ext
      intro i
      exact hR (congrArg TripleLabel.row (hf i))

/-- The selected sparse summands are actual pairs of retained labelled
paths, not arbitrary coefficient/key pairs. -/
def SparsePair (k r h j : ℕ) (e : Fin 8 → Fin 18) :=
  {pq : LabelledPath × LabelledPath //
    pq.1 ∈ labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h ∧
    pq.2 ∈ labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j ∧
    pq.1.term.1 &&& pq.2.term.1 = 0 ∧
    pq.2.term.1 % 65536 == 65535 - pq.1.term.1 % 65536 ∧
    (productTerm pq.1.term pq.2.term).1 / 65536 = r}

/-- Only nonzero physical terms of the correct independent high counts. -/
def GuardedPerm (k h j : ℕ) (R : Fin 8 → ℕ) (e : Fin 8 → Fin 18) :=
  {v : ThreePerm // physicalNonzero k R e v ∧ halfHighA k R v = h ∧ halfHighB k R v = j}

def summandRel (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (e : Fin 8 → Fin 18) (pq : SparsePair k r h j e)
    (v : GuardedPerm k h j (selectedRow k r hlen) e) : Prop :=
  pq.val.1.labels = permLabels k (selectedRow k r hlen) v.val halfIndicesA.reverse ∧
  pq.val.2.labels = permLabels k (selectedRow k r hlen) v.val halfIndicesB.reverse

theorem summandRel_uniquePerm (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (e : Fin 8 → Fin 18) (pq : SparsePair k r h j e)
    (v w : GuardedPerm k h j (selectedRow k r hlen) e)
    (hv : summandRel k r h j hlen e pq v) (hw : summandRel k r h j hlen e pq w) :
    v = w := by
  apply Subtype.ext
  apply permLabels_joined_injective k _ (selectedRow_injective k r hlen)
  have h₁ := hv.1.symm.trans hw.1
  have h₂ := hv.2.symm.trans hw.2
  simpa only [permLabels,joinedIndices,List.map_append] using congrArg₂ List.append h₁ h₂

theorem summandRel_uniquePair (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (e : Fin 8 → Fin 18) (pq ab : SparsePair k r h j e)
    (v : GuardedPerm k h j (selectedRow k r hlen) e)
    (hp : summandRel k r h j hlen e pq v) (ha : summandRel k r h j hlen e ab v) :
    pq = ab := by
  apply Subtype.ext
  apply Prod.ext
  · exact labelledMinor_path_unique pq.property.1 ab.property.1 (hp.1.trans ha.1.symm)
  · exact labelledMinor_path_unique pq.property.2.1 ab.property.2.1 (hp.2.trans ha.2.symm)

theorem summandRel_existsPerm (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (e : Fin 8 → Fin 18) (pq : SparsePair k r h j e) :
    ∃ v : GuardedPerm k h j (selectedRow k r hlen) e, summandRel k r h j hlen e pq v := by
  obtain ⟨v,hn,hh,hj',hpl,hql⟩ := retained_selectedPerm k r hlen e h j
    pq.property.1 pq.property.2.1 pq.property.2.2.1 pq.property.2.2.2.2
  exact ⟨⟨v,hn,hh,hj'⟩,hpl,hql⟩

theorem summandRel_existsPair (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (e : Fin 8 → Fin 18)
    (v : GuardedPerm k h j (selectedRow k r hlen) e) :
    ∃ pq : SparsePair k r h j e, summandRel k r h j hlen e pq v := by
  obtain ⟨p,hp,q,hq,hpl,hql,hd,hc,hr'⟩ := selectedPerm_retained k r hlen hr v.val e h j
    v.property.1 v.property.2.1 v.property.2.2
  exact ⟨⟨(p,q),hp,hq,hd,hc,hr'⟩,hpl,hql⟩

/-- Exact bijection between the two guarded summand sets; both existence
directions are the literal recursive paths, and no duplicates survive. -/
noncomputable def summandEquiv (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (e : Fin 8 → Fin 18) :
    SparsePair k r h j e ≃ GuardedPerm k h j (selectedRow k r hlen) e where
  toFun pq := Classical.choose (summandRel_existsPerm k r h j hlen e pq)
  invFun v := Classical.choose (summandRel_existsPair k r h j hlen hr e v)
  left_inv pq := summandRel_uniquePair k r h j hlen e _ _
    (Classical.choose (summandRel_existsPerm k r h j hlen e pq))
    (Classical.choose_spec (summandRel_existsPair k r h j hlen hr e _))
    (Classical.choose_spec (summandRel_existsPerm k r h j hlen e pq))
  right_inv v := summandRel_uniquePerm k r h j hlen e
    (Classical.choose (summandRel_existsPair k r h j hlen hr e v)) _ _
    (Classical.choose_spec (summandRel_existsPerm k r h j hlen e _))
    (Classical.choose_spec (summandRel_existsPair k r h j hlen hr e v))

theorem summandEquiv_rel (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (e : Fin 8 → Fin 18) (pq : SparsePair k r h j e) :
    summandRel k r h j hlen e pq ((summandEquiv k r h j hlen hr e) pq) :=
  Classical.choose_spec (summandRel_existsPerm k r h j hlen e pq)

theorem summandEquiv_value (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (hb : 14+2*k ≤ 22) (e : Fin 8 → Fin 18)
    (pq : SparsePair k r h j e) :
    ((productTerm pq.val.1.term pq.val.2.term).2 : ℂ) =
      physicalSummand k (selectedRow k r hlen) e ((summandEquiv k r h j hlen hr e) pq).val := by
  let v := (summandEquiv k r h j hlen hr e) pq
  have hrel := summandEquiv_rel k r h j hlen hr e pq
  have hbound (i : Fin 8) : selectedRow k r hlen i < 22 := by
    have hi := ((occupied_mem_bit k r _).mp (selectedRow_mem k r hlen i)).1
    omega
  exact permPaths_coeff (selectedRow_strictMono k r hlen) hbound v.val e
    pq.property.1 pq.property.2.1 pq.property.2.2.1 hrel.1 hrel.2 v.property.1

end FQHEResearch.ChargedB09
