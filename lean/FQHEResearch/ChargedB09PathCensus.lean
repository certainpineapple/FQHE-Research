import FQHEResearch.ChargedB09LabelledMinor

/-! No multiplicities are introduced by the exact label enumeration.
The proof uses list Pairwise machinery, not finite exhaustive enumeration. -/
namespace FQHEResearch.ChargedB09

theorem labelledEntries_nodup (k e r : ℕ) :
    (labelledEntries k e r).Nodup := by
  unfold labelledEntries
  dsimp only
  split
  · exact List.nodup_nil
  · split
    · exact List.nodup_nil
    · rw [List.Nodup,List.pairwise_filterMap]
      apply List.Pairwise.imp (l := List.range 8) _ List.nodup_range
      intro a b hab u hu v hv he
      rw [Option.mem_def] at hu hv
      split at hu
      · split at hv
        · have h₁ := Option.some.inj hu
          have h₂ := Option.some.inj hv
          apply hab
          exact (congrArg TripleLabel.x h₁).trans
            ((congrArg TripleLabel.x he).trans (congrArg TripleLabel.x h₂).symm)
        · contradiction
      · contradiction

theorem labelledColumn_nodup (k e : ℕ) (high : Bool) :
    (labelledColumn k e high).Nodup := by
  unfold labelledColumn
  dsimp only
  rw [List.Nodup,List.pairwise_flatMap]
  refine ⟨fun r _ => labelledEntries_nodup k e r,?_⟩
  have hr : (if high then List.range' 10 (4+2*k) else List.range 10).Nodup := by
    cases high
    · exact List.nodup_range
    · exact List.nodup_range'
  apply List.Pairwise.imp _ hr
  intro r s hrs u hu v hv he
  have h₁ := (labelledEntries_spec hu).1
  have h₂ := (labelledEntries_spec hv).1
  exact hrs (h₁.symm.trans ((congrArg TripleLabel.row he).trans h₂))

private theorem appendLabel_labels_inj {p q : LabelledPath} {u v : TripleLabel}
    (h : appendLabel p u = appendLabel q v) :
    p.labels = q.labels ∧ u = v := by
  have he := congrArg LabelledPath.labels h
  change p.labels ++ [u] = q.labels ++ [v] at he
  obtain ⟨h₁,h₂⟩ := List.append_inj' he rfl
  exact ⟨h₁,(List.cons.inj h₂).1⟩

/-- The path constructor is injective on a retained fibre: its previous
labels identify the previous accumulator uniquely, and its last label
identifies the new column choice. -/
theorem pathWedge_nodup (a : List LabelledPath) (b : List TripleLabel)
    (ha : a.Nodup) (hb : b.Nodup)
    (hkey : ∀ p ∈ a, ∀ q ∈ a, p.labels = q.labels → p = q) :
    (pathWedge a b).Nodup := by
  unfold pathWedge
  rw [List.Nodup,List.pairwise_flatMap]
  constructor
  · intro p hp
    rw [List.pairwise_filterMap]
    apply List.Pairwise.imp _ hb
    intro u v huv x hx y hy he
    rw [Option.mem_def] at hx hy
    split at hx
    · split at hy
      · have hh := (Option.some.inj hx).trans (he.trans (Option.some.inj hy).symm)
        exact huv (appendLabel_labels_inj hh).2
      · contradiction
    · contradiction
  · apply List.Pairwise.imp_of_mem _ ha
    intro p q hp hq hpq x hx y hy he
    obtain ⟨u,hu,hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨v,hv,hy⟩ := List.mem_filterMap.mp hy
    split at hx
    · split at hy
      · have hh := (Option.some.inj hx).trans (he.trans (Option.some.inj hy).symm)
        exact hpq (hkey p hp q hq (appendLabel_labels_inj hh).1)
      · contradiction
    · contradiction

/-- Both branches of the high-count recursion are disjoint as labelled
paths, since their final row belongs to disjoint literal ranges. -/
theorem labelledMinor_nodup (k : ℕ) (es : List ℕ) (h : ℕ) :
    (labelledMinor k es h).Nodup := by
  induction es generalizing h with
  | nil =>
    unfold labelledMinor
    split
    · simp
    · exact List.nodup_nil
  | cons e es ih =>
    have hlow := pathWedge_nodup (labelledMinor k es h)
      (labelledColumn k e false) (ih h) (labelledColumn_nodup k e false)
      (fun _ hp _ hq he => labelledMinor_path_unique hp hq he)
    rw [labelledMinor]
    by_cases hh : h == 0
    · simpa only [if_pos hh,List.append_nil] using hlow
    · rw [if_neg hh,List.Nodup,List.pairwise_append]
      refine ⟨hlow,pathWedge_nodup (labelledMinor k es (h-1))
        (labelledColumn k e true) (ih (h-1)) (labelledColumn_nodup k e true)
        (fun _ hp _ hq he => labelledMinor_path_unique hp hq he),?_⟩
      intro p hp q hq he
      obtain ⟨a,ha,u,hu,hd,hap⟩ := pathWedge_mem.mp hp
      obtain ⟨b,hb,v,hv,hd',hbq⟩ := pathWedge_mem.mp hq
      have huv := (appendLabel_labels_inj (hap.trans (he.trans hbq.symm))).2
      have hlo : u.row < 10 := (labelledColumn_spec hu).1
      have hhi : 10 ≤ v.row ∧ v.row < 14+2*k := (labelledColumn_spec hv).1
      rw [huv] at hlo
      omega

/-- The length counts exactly one label per input electronic site, not
one per occupied row or one per compressed key. -/
theorem labelledMinor_length {k : ℕ} {es : List ℕ} {h : ℕ} {p : LabelledPath}
    (hp : p ∈ labelledMinor k es h) : p.labels.length = es.length := by
  induction es generalizing h p with
  | nil =>
    by_cases hh : h == 0
    · have he : p = ⟨[],(0,1)⟩ := by simpa [labelledMinor,hh] using hp
      subst p
      rfl
    · simp [labelledMinor,hh] at hp
  | cons e es ih =>
    rw [labelledMinor,List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
      simp only [appendLabel,List.length_append,List.length_cons,List.length_nil]
      rw [ih hq] <;> omega
    · by_cases hh : h == 0
      · simp [hh] at hp
      · rw [if_neg hh] at hp
        obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
        simp only [appendLabel,List.length_append,List.length_cons,List.length_nil]
        rw [ih hq] <;> omega

end FQHEResearch.ChargedB09
