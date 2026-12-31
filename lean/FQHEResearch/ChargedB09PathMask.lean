import FQHEResearch.ChargedB09LabelledMinor

/-! The exact retained-path accumulator is the disjoint sum of its
literal masks. The contract complement and selected row key are not
assumed as extra hypotheses on the original projection. -/
namespace FQHEResearch.ChargedB09

def pathMasks (p : LabelledPath) : List ℕ :=
  p.labels.map (fun u => u.encode.1)

private theorem clean_append_of_disjoint_sum (a b : List ℕ)
    (ha : Clean a) (hb : Clean b) (hd : a.sum &&& b.sum = 0) :
    Clean (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons t a ih =>
    rw [Clean] at ha
    have ht : t &&& a.sum = 0 := (clean_head t a ha.2).mpr ha.1
    rw [List.sum_cons,join_left ht] at hd
    rw [List.cons_append,Clean]
    refine ⟨?_,ih ha.2 hd.2⟩
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ha.1 x hx
    · exact (clean_head t b hb).mp hd.1 x hx

private theorem appendLabel_mask_sum_clean {p : LabelledPath} (u : TripleLabel)
    (hs : p.term.1 = (pathMasks p).sum) (hc : Clean (pathMasks p))
    (hd : p.term.1 &&& u.encode.1 = 0) :
    (appendLabel p u).term.1 = (pathMasks (appendLabel p u)).sum ∧
      Clean (pathMasks (appendLabel p u)) := by
  have he : pathMasks (appendLabel p u) = pathMasks p ++ [u.encode.1] := by
    simp only [pathMasks,appendLabel,List.map_append,List.map_cons,List.map_nil]
  rw [he]
  refine ⟨?_,clean_append_of_disjoint_sum _ _ hc ?_ ?_⟩
  · simp only [appendLabel,productTerm,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    rw [hs]
  · simp [Clean]
  · simpa only [List.sum_cons,List.sum_nil,add_zero,← hs] using hd

theorem labelledMinor_mask_sum_clean {k : ℕ} {es : List ℕ} {h : ℕ} {p : LabelledPath}
    (hp : p ∈ labelledMinor k es h) :
    p.term.1 = (pathMasks p).sum ∧ Clean (pathMasks p) := by
  induction es generalizing h p with
  | nil =>
    by_cases hh : h == 0
    · have he : p = ⟨[],(0,1)⟩ := by simpa [labelledMinor,hh] using hp
      subst p
      exact ⟨rfl,trivial⟩
    · simp [labelledMinor,hh] at hp
  | cons e es ih =>
    rw [labelledMinor,List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
      obtain ⟨hs,hc⟩ := ih hq
      exact appendLabel_mask_sum_clean u hs hc hd
    · by_cases hh : h == 0
      · simp [hh] at hp
      · rw [if_neg hh] at hp
        obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
        obtain ⟨hs,hc⟩ := ih hq
        exact appendLabel_mask_sum_clean u hs hc hd

theorem clean_sum_testBit (a : List ℕ) (ha : Clean a) (i : ℕ) :
    a.sum.testBit i = true ↔ ∃ x ∈ a, x.testBit i = true := by
  induction a with
  | nil => simp
  | cons t a ih =>
    rw [Clean] at ha
    have hd : t &&& a.sum = 0 := (clean_head t a ha.2).mpr ha.1
    rw [List.sum_cons,← or_of_disjoint t a.sum hd,Nat.testBit_or,Bool.or_eq_true,ih ha.2]
    constructor
    · rintro (ht|⟨x,hx,hi⟩)
      · exact ⟨t,List.mem_cons_self,ht⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,hi⟩
    · rintro ⟨x,hx,hi⟩
      rcases List.mem_cons.mp hx with h|h
      · exact Or.inl (h ▸ hi)
      · exact Or.inr ⟨x,h,hi⟩

theorem labelledMinor_testBit {k : ℕ} {es : List ℕ} {h : ℕ} {p : LabelledPath}
    (hp : p ∈ labelledMinor k es h) (i : ℕ) :
    p.term.1.testBit i = true ↔ ∃ u ∈ p.labels, u.encode.1.testBit i = true := by
  obtain ⟨hs,hc⟩ := labelledMinor_mask_sum_clean hp
  rw [hs,clean_sum_testBit _ hc]
  constructor
  · rintro ⟨x,hx,hi⟩
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hx
    exact ⟨u,hu,he.symm ▸ hi⟩
  · rintro ⟨u,hu,hi⟩
    exact ⟨u.encode.1,List.mem_map.mpr ⟨u,hu,rfl⟩,hi⟩

/-- Exact low-16 complement of the contraction: no numerical tolerance
and no carry into the selected-row field. This equivalence itself does
not yet assert any physical assignment has been enumerated. -/
theorem low16_complement_iff (a b : ℕ) :
    b % 65536 == 65535 - a % 65536 ↔ (a+b) % 65536 = 65535 := by
  rw [compatible_full_low16 a (b,0),Nat.add_mod]
  have ha := Nat.mod_lt a (by decide : 0 < 65536)
  have hb := Nat.mod_lt b (by decide : 0 < 65536)
  omega

theorem labelledHalves_contract_mask {k : ℕ} {es fs : List ℕ} {h j : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k fs j)
    (hd : p.term.1 &&& q.term.1 = 0) :
    Clean (pathMasks p ++ pathMasks q) ∧
      (productTerm p.term q.term).1 = (pathMasks p ++ pathMasks q).sum ∧
      (q.term.1 % 65536 == 65535 - p.term.1 % 65536 ↔
        (productTerm p.term q.term).1 % 65536 = 65535) := by
  obtain ⟨hs,hc⟩ := labelledMinor_mask_sum_clean hp
  obtain ⟨ht,he⟩ := labelledMinor_mask_sum_clean hq
  refine ⟨clean_append_of_disjoint_sum _ _ hc he ?_,?_,?_⟩
  · rwa [← hs,← ht]
  · change p.term.1 + q.term.1 = _
    rw [List.sum_append,hs,ht]
  · exact low16_complement_iff _ _

end FQHEResearch.ChargedB09
