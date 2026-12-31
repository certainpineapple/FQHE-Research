import FQHEResearch.ChargedB09PathMask
import FQHEResearch.ChargedB09AggregateSign

/-! Coefficients of the actual sparse labelled paths, including the
crossing sign between the two contracted four-column halves. -/
namespace FQHEResearch.ChargedB09

theorem productTerm_value (a b : Term) :
    (productTerm a b).2 =
      signBit (K:=ℤ) (parityBit a.1 b.1) * (a.2*b.2) := by
  simp only [productTerm,zero_inversions,signBit]
  cases parityBit a.1 b.1 <;> simp

theorem flips_join (a b : List ℕ) (ha : Clean a) (hb : Clean b)
    (hd : a.sum &&& b.sum = 0) :
    flips (K:=ℤ) (a++b) = flips a * flips b * signBit (parityBit a.sum b.sum) := by
  induction a with
  | nil => simp [flips,signBit,parityBit,prefixBits,above]
  | cons t a ih =>
    rw [Clean] at ha
    have ht : t &&& a.sum = 0 := (clean_head t a ha.2).mpr ha.1
    have hd' := (join_left ht).mp (show (t+a.sum) &&& b.sum = 0 by simpa only [List.sum_cons] using hd)
    simp only [List.cons_append,flips,List.map_append,List.prod_append,List.sum_cons]
    rw [ih ha.2 hd'.2,← flips_head t b hb,
      ← xor_of_disjoint t a.sum ht,parity_left,signBit_xor]
    ring

private theorem appendLabel_coeff (p : LabelledPath) (u : TripleLabel)
    (hs : p.term.1 = (pathMasks p).sum) (hc : Clean (pathMasks p))
    (hv : p.term.2 = flips (K:=ℤ) (pathMasks p) *
      (p.labels.map TripleLabel.value).prod)
    (hd : p.term.1 &&& u.encode.1 = 0) :
    (appendLabel p u).term.2 = flips (K:=ℤ) (pathMasks (appendLabel p u)) *
      ((appendLabel p u).labels.map TripleLabel.value).prod := by
  have he : pathMasks (appendLabel p u) = pathMasks p ++ [u.encode.1] := by
    simp only [pathMasks,appendLabel,List.map_append,List.map_cons,List.map_nil]
  have hd' : (pathMasks p).sum &&& ([u.encode.1] : List ℕ).sum = 0 := by
    simpa only [List.sum_cons,List.sum_nil,add_zero,← hs] using hd
  rw [he,flips_join _ _ hc (by simp [Clean]) hd']
  change (productTerm p.term u.encode).2 = _
  rw [productTerm_value,hs,hv]
  simp only [appendLabel,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,add_zero,mul_one,
    flips,TripleLabel.encode]
  ring

theorem labelledMinor_coeff {k : ℕ} {es : List ℕ} {h : ℕ} {p : LabelledPath}
    (hp : p ∈ labelledMinor k es h) :
    p.term.2 = flips (K:=ℤ) (pathMasks p) * (p.labels.map TripleLabel.value).prod := by
  induction es generalizing h p with
  | nil =>
    by_cases hh : h == 0
    · have he : p = ⟨[],(0,1)⟩ := by simpa [labelledMinor,hh] using hp
      subst p
      simp [pathMasks,flips]
    · simp [labelledMinor,hh] at hp
  | cons e es ih =>
    rw [labelledMinor,List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
      obtain ⟨hs,hc⟩ := labelledMinor_mask_sum_clean hq
      exact appendLabel_coeff q u hs hc (ih hq) hd
    · by_cases hh : h == 0
      · simp [hh] at hp
      · rw [if_neg hh] at hp
        obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
        obtain ⟨hs,hc⟩ := labelledMinor_mask_sum_clean hq
        exact appendLabel_coeff q u hs hc (ih hq) hd

theorem labelledHalves_coeff {k : ℕ} {es fs : List ℕ} {h j : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k fs j) (hd : p.term.1 &&& q.term.1 = 0) :
    (productTerm p.term q.term).2 =
      flips (K:=ℤ) (pathMasks p ++ pathMasks q) *
        ((p.labels ++ q.labels).map TripleLabel.value).prod := by
  obtain ⟨hs,hc⟩ := labelledMinor_mask_sum_clean hp
  obtain ⟨ht,he⟩ := labelledMinor_mask_sum_clean hq
  have hd' : (pathMasks p).sum &&& (pathMasks q).sum = 0 := by rwa [← hs,← ht]
  rw [productTerm_value,hs,ht,labelledMinor_coeff hp,labelledMinor_coeff hq,
    flips_join _ _ hc he hd',List.map_append,List.prod_append]
  ring

private theorem list_prod_ofFn {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).prod = ∏ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,ih]

/-- Exact ordered list inversion product, no factorial search and no
assumption on the coefficient signs. -/
theorem flips_ofFn {n : ℕ} (f : Fin n → ℕ) :
    flips (K:=ℤ) (List.ofFn f) = ∏ i : Fin n, ∏ j : Fin n,
      if i < j then signBit (parityBit (f i) (f j)) else 1 := by
  induction n with
  | zero => simp [flips]
  | succ n ih =>
    rw [List.ofFn_succ,flips,ih,Fin.prod_univ_succ]
    congr 1
    · rw [Fin.prod_univ_succ,List.map_ofFn,list_prod_ofFn]
      simp
    · apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_succ]
      simp

theorem flips_triplePerm {R : Fin 8 → ℕ} (hR : StrictMono R)
    (hbound : ∀ i, R i < 22) (v : ThreePerm) :
    flips (K:=ℤ) (List.ofFn (tripleMask R (permAssignments v))) =
      ((Equiv.Perm.sign v.1 : ℤ)) * ((Equiv.Perm.sign v.2.1 : ℤ)) *
        ((Equiv.Perm.sign v.2.2 : ℤ)) := by
  rw [flips_ofFn]
  exact tripleInversionProduct_eq_sign hR hbound v

end FQHEResearch.ChargedB09
