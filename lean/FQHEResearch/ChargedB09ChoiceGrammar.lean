import FQHEResearch.ChargedB09PathMask

/-! The exact local column grammar, separated from the mask accumulator.
In particular the two high counts are not discarded when passing from
labelled paths to permutations. -/
namespace FQHEResearch.ChargedB09

/-- The recursion visits the electronic list in reverse order. Each
choice is an actual nonzero, grade-guarded literal column entry. -/
inductive LocalChoices (k : ℕ) : List ℕ → ℕ → List TripleLabel → Prop
  | nil : LocalChoices k [] 0 []
  | low {e : ℕ} {es : List ℕ} {h : ℕ} {l : List TripleLabel} {u : TripleLabel}
      (prev : LocalChoices k es h l) (entry : u ∈ labelledColumn k e false) :
      LocalChoices k (e::es) h (l++[u])
  | high {e : ℕ} {es : List ℕ} {h : ℕ} {l : List TripleLabel} {u : TripleLabel}
      (prev : LocalChoices k es h l) (entry : u ∈ labelledColumn k e true) :
      LocalChoices k (e::es) (h+1) (l++[u])

theorem labelledMinor_localChoices {k : ℕ} {es : List ℕ} {h : ℕ} {p : LabelledPath}
    (hp : p ∈ labelledMinor k es h) : LocalChoices k es h p.labels := by
  induction es generalizing h p with
  | nil =>
    by_cases hh : h == 0
    · have he : p = ⟨[],(0,1)⟩ := by simpa [labelledMinor,hh] using hp
      have hz : h = 0 := eq_of_beq hh
      subst p
      subst h
      exact LocalChoices.nil
    · simp [labelledMinor,hh] at hp
  | cons e es ih =>
    rw [labelledMinor,List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
      exact LocalChoices.low (ih hq) hu
    · by_cases hh : h == 0
      · simp [hh] at hp
      · rw [if_neg hh] at hp
        obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
        have hn : h ≠ 0 := fun he => hh (by simp [he])
        have he : h-1+1 = h := by omega
        exact he ▸ LocalChoices.high (ih hq) hu

private theorem clean_snoc_prior (a : List ℕ) (x : ℕ)
    (hc : Clean (a++[x])) : Clean a ∧ a.sum &&& x = 0 := by
  induction a with
  | nil => simp [Clean]
  | cons t a ih =>
    rw [List.cons_append,Clean] at hc
    obtain ⟨ha,hd⟩ := ih hc.2
    have ht : ∀ y ∈ a, t &&& y = 0 := fun y hy =>
      hc.1 y (List.mem_append.mpr (Or.inl hy))
    have htx : t &&& x = 0 := hc.1 x (List.mem_append.mpr (Or.inr (by simp)))
    rw [Clean,List.sum_cons,join_left ((clean_head t a ha).mpr ht)]
    exact ⟨⟨ht,ha⟩,htx,hd⟩

/-- Every list of legal local choices, with the *precise* high count
and mutually disjoint triple masks, occurs as an actual retained path.
No extra condition on its accumulated coefficient is imposed. -/
theorem localChoices_exists_path {k : ℕ} {es : List ℕ} {h : ℕ} {l : List TripleLabel}
    (hl : LocalChoices k es h l) (hc : Clean (l.map (fun u => u.encode.1))) :
    ∃ p ∈ labelledMinor k es h, p.labels = l := by
  induction hl with
  | nil =>
    exact ⟨⟨[],(0,1)⟩,by simp [labelledMinor],rfl⟩
  | @low e es h l u prev entry ih =>
    have hclean : Clean (l.map (fun v => v.encode.1) ++ [u.encode.1]) := by
      simpa only [List.map_append,List.map_cons,List.map_nil] using hc
    obtain ⟨ha,hd⟩ := clean_snoc_prior _ _ hclean
    obtain ⟨p,hp,hpl⟩ := ih ha
    have hsum := (labelledMinor_mask_sum_clean hp).1
    have hdis : p.term.1 &&& u.encode.1 = 0 := by
      rw [hsum,pathMasks,hpl]
      exact hd
    refine ⟨appendLabel p u,?_,?_⟩
    · rw [labelledMinor,List.mem_append]
      exact Or.inl (pathWedge_mem.mpr ⟨p,hp,u,entry,hdis,rfl⟩)
    · simp only [appendLabel,hpl]
  | @high e es h l u prev entry ih =>
    have hclean : Clean (l.map (fun v => v.encode.1) ++ [u.encode.1]) := by
      simpa only [List.map_append,List.map_cons,List.map_nil] using hc
    obtain ⟨ha,hd⟩ := clean_snoc_prior _ _ hclean
    obtain ⟨p,hp,hpl⟩ := ih ha
    have hsum := (labelledMinor_mask_sum_clean hp).1
    have hdis : p.term.1 &&& u.encode.1 = 0 := by
      rw [hsum,pathMasks,hpl]
      exact hd
    have hne : ¬ (h+1 == 0) := by simp
    have hsub : h+1-1 = h := by omega
    refine ⟨appendLabel p u,?_,?_⟩
    · rw [labelledMinor,List.mem_append,if_neg hne,hsub]
      exact Or.inr (pathWedge_mem.mpr ⟨p,hp,u,entry,hdis,rfl⟩)
    · simp only [appendLabel,hpl]

/-- Exact two-way characterization of the no-dup labelled enumeration. -/
theorem labelledMinor_choices_iff (k : ℕ) (es : List ℕ) (h : ℕ) (l : List TripleLabel) :
    (∃ p ∈ labelledMinor k es h, p.labels = l) ↔
      LocalChoices k es h l ∧ Clean (l.map (fun u => u.encode.1)) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨labelledMinor_localChoices hp,(labelledMinor_mask_sum_clean hp).2⟩
  · rintro ⟨hl,hc⟩
    exact localChoices_exists_path hl hc

/-- Number of choices in the high row field is exactly the original
minor argument, including when the requested high count is impossible. -/
theorem LocalChoices.high_count {k : ℕ} {es : List ℕ} {h : ℕ} {l : List TripleLabel}
    (hl : LocalChoices k es h l) :
    (l.filter (fun u => decide (10 ≤ u.row))).length = h := by
  induction hl with
  | nil => rfl
  | @low e es h l u prev entry ih =>
    have hr : u.row < 10 := (labelledColumn_spec entry).1
    have hn : ¬ 10 ≤ u.row := by omega
    simp [List.filter_append,hn,ih]
  | @high e es h l u prev entry ih =>
    have hr : 10 ≤ u.row ∧ u.row < 14+2*k := (labelledColumn_spec entry).1
    simp [List.filter_append,hr.1,ih]

end FQHEResearch.ChargedB09
