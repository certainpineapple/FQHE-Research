import FQHEResearch.ChargedB09PathMask
import FQHEResearch.ChargedB09PathCensus

/-! Indexed form of the retained eight-site path, before any sum over
physical permutations. All row and local-coefficient guards remain. -/
namespace FQHEResearch.ChargedB09

private theorem shift_disjoint (a b : ℕ) (h : a ≠ b) :
    (1 <<< a) &&& (1 <<< b) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
  by_cases hi : a = i
  · have hj : b ≠ i := fun he => h (hi.trans he.symm)
    simp [hi,hj]
  · simp [hi]

theorem label_encode_slots (u : TripleLabel) (hx : u.x < 8) (hy : u.y < 8) :
    u.encode.1 = slotBits u.x u.y u.row := by
  have h₁ := shift_disjoint u.x (8+u.y) (by omega)
  have h₂ := shift_disjoint u.x (16+u.row) (by omega)
  have h₃ := shift_disjoint (8+u.y) (16+u.row) (by omega)
  have h₄ := (join_left h₁).mpr ⟨h₂,h₃⟩
  change (1 <<< u.x)+(1 <<< (8+u.y))+(1 <<< (16+u.row)) = _
  rw [slotBits,xor_of_disjoint _ _ h₁,xor_of_disjoint _ _ h₄]

theorem clean_getElem_disjoint (a : List ℕ) (ha : Clean a)
    (i j : ℕ) (hi : i < a.length) (hj : j < a.length) (hne : i ≠ j) :
    a[i] &&& a[j] = 0 := by
  induction a generalizing i j with
  | nil => simp at hi
  | cons t a ih =>
    rw [Clean] at ha
    cases i with
    | zero =>
      cases j with
      | zero => exact (hne rfl).elim
      | succ j =>
        have hj' : j < a.length := by simpa using hj
        change t &&& a[j] = 0
        exact ha.1 _ (List.getElem_mem hj')
    | succ i =>
      have hi' : i < a.length := by simpa using hi
      cases j with
      | zero =>
        change a[i] &&& t = 0
        rw [Nat.and_comm]
        exact ha.1 _ (List.getElem_mem hi')
      | succ j =>
        have hj' : j < a.length := by simpa using hj
        change a[i] &&& a[j] = 0
        exact ih ha.2 i j hi' hj' (fun h => hne (congrArg Nat.succ h))

theorem labelledMinor_label_bounds {k : ℕ} {es : List ℕ} {h : ℕ}
    {p : LabelledPath} (hp : p ∈ labelledMinor k es h) :
    ∀ u ∈ p.labels, u.x < 8 ∧ u.y < 8 ∧ u.row < 14+2*k ∧ u.value ≠ 0 := by
  induction es generalizing h p with
  | nil =>
    by_cases hh : h == 0
    · have he : p = ⟨[],(0,1)⟩ := by simpa [labelledMinor,hh] using hp
      subst p
      simp
    · simp [labelledMinor,hh] at hp
  | cons e es ih =>
    rw [labelledMinor,List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
      intro v hv
      change v ∈ q.labels ++ [u] at hv
      rcases List.mem_append.mp hv with hv|hv
      · exact ih hq v hv
      · have he : v = u := List.mem_singleton.mp hv
        subst v
        obtain ⟨hr,hx,hy,_,_,hn⟩ := labelledColumn_spec hu
        change u.row < 10 at hr
        exact ⟨hx,hy,by omega,hn⟩
    · by_cases hh : h == 0
      · simp [hh] at hp
      · rw [if_neg hh] at hp
        obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
        intro v hv
        change v ∈ q.labels ++ [u] at hv
        rcases List.mem_append.mp hv with hv|hv
        · exact ih hq v hv
        · have he : v = u := List.mem_singleton.mp hv
          subst v
          obtain ⟨hr,hx,hy,_,_,hn⟩ := labelledColumn_spec hu
          change 10 ≤ u.row ∧ u.row < 14+2*k at hr
          exact ⟨hx,hy,hr.2,hn⟩

def indexedLabel (l : List TripleLabel) (hlen : l.length = 8) (i : Fin 8) : TripleLabel :=
  l[i.val]'(hlen.symm ▸ i.isLt)

private theorem indexedLabel_mem (l : List TripleLabel) (hlen : l.length = 8)
    (i : Fin 8) : indexedLabel l hlen i ∈ l :=
  List.getElem_mem (hlen.symm ▸ i.isLt)

theorem full_label_disjoint (l : List TripleLabel) (hlen : l.length = 8)
    (hc : Clean (l.map (fun u => u.encode.1))) (i j : Fin 8) (hne : i ≠ j) :
    (indexedLabel l hlen i).encode.1 &&& (indexedLabel l hlen j).encode.1 = 0 := by
  have hi : i.val < (l.map (fun u => u.encode.1)).length := by simpa [hlen] using i.isLt
  have hj : j.val < (l.map (fun u => u.encode.1)).length := by simpa [hlen] using j.isLt
  have hd := clean_getElem_disjoint _ hc i.val j.val hi hj (fun h => hne (Fin.ext h))
  simpa only [List.getElem_map,indexedLabel] using hd

/-- The chosen-row index has to be in the physical row list R; this is
a consequence of the later exact row-mask readout, not an assertion
that all retained paths have the prescribed row mask. -/
noncomputable def labelAssignment (l : List TripleLabel) (hlen : l.length = 8)
    (hb : ∀ u ∈ l, u.x < 8 ∧ u.y < 8) (R : Fin 8 → ℕ)
    (hr : ∀ u ∈ l, ∃ r : Fin 8, R r = u.row) : TripleAssignment :=
  (fun i => ⟨(indexedLabel l hlen i).x,(hb (indexedLabel l hlen i) (indexedLabel_mem l hlen i)).1⟩,
    fun i => ⟨(indexedLabel l hlen i).y,(hb (indexedLabel l hlen i) (indexedLabel_mem l hlen i)).2⟩,
    fun i => Classical.choose (hr (indexedLabel l hlen i) (indexedLabel_mem l hlen i)))

theorem labelAssignment_mask (l : List TripleLabel) (hlen : l.length = 8)
    (hb : ∀ u ∈ l, u.x < 8 ∧ u.y < 8) (R : Fin 8 → ℕ)
    (hr : ∀ u ∈ l, ∃ r : Fin 8, R r = u.row) (i : Fin 8) :
    tripleMask R (labelAssignment l hlen hb R hr) i = (indexedLabel l hlen i).encode.1 := by
  have he : R (Classical.choose (hr (indexedLabel l hlen i)
      (indexedLabel_mem l hlen i))) = (indexedLabel l hlen i).row :=
    Classical.choose_spec (hr (indexedLabel l hlen i) (indexedLabel_mem l hlen i))
  change slotBits (indexedLabel l hlen i).x (indexedLabel l hlen i).y
    (R (Classical.choose (hr (indexedLabel l hlen i) (indexedLabel_mem l hlen i)))) = _
  rw [he,label_encode_slots _ (hb _ (indexedLabel_mem l hlen i)).1
    (hb _ (indexedLabel_mem l hlen i)).2]

theorem labelAssignment_disjoint (l : List TripleLabel) (hlen : l.length = 8)
    (hb : ∀ u ∈ l, u.x < 8 ∧ u.y < 8) (R : Fin 8 → ℕ)
    (hr : ∀ u ∈ l, ∃ r : Fin 8, R r = u.row)
    (hc : Clean (l.map (fun u => u.encode.1))) :
    DisjointAssignment R (labelAssignment l hlen hb R hr) := by
  intro i j hne
  rw [labelAssignment_mask,labelAssignment_mask]
  exact full_label_disjoint l hlen hc i j hne

/-- A selected, clean eight-label path gives exactly one triple of
permutations. This invokes the existing exact bijection rather than
another factorial enumeration. -/
theorem labelAssignment_uniquePerm (l : List TripleLabel) (hlen : l.length = 8)
    (hb : ∀ u ∈ l, u.x < 8 ∧ u.y < 8) (R : Fin 8 → ℕ)
    (hr : ∀ u ∈ l, ∃ r : Fin 8, R r = u.row)
    (hc : Clean (l.map (fun u => u.encode.1))) (hR : Function.Injective R) :
    ∃! v : ThreePerm, permAssignments v = labelAssignment l hlen hb R hr := by
  let w : {u : TripleAssignment // DisjointAssignment R u} :=
    ⟨labelAssignment l hlen hb R hr,labelAssignment_disjoint l hlen hb R hr hc⟩
  let E := assignmentEquiv R hR
  refine ⟨E.symm w,?_,?_⟩
  · exact congrArg Subtype.val (E.apply_symm_apply w)
  · intro v hv
    apply E.injective
    rw [E.apply_symm_apply]
    exact Subtype.ext hv

/-- Eight labels of two real retained halves, with their original high
counts h and j, give a unique permutation triple whenever the selected
row list contains precisely those labels. -/
theorem labelledHalves_uniquePerm {k : ℕ} {es fs : List ℕ} {h j : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k fs j) (hlen : es.length + fs.length = 8)
    (hd : p.term.1 &&& q.term.1 = 0)
    (R : Fin 8 → ℕ) (hR : Function.Injective R)
    (hr : ∀ u ∈ p.labels ++ q.labels, ∃ r : Fin 8, R r = u.row) :
    ∃ v : ThreePerm, ∀ i : Fin 8,
      tripleMask R (permAssignments v) i =
        (indexedLabel (p.labels ++ q.labels)
          (by rw [List.length_append,labelledMinor_length hp,labelledMinor_length hq]; exact hlen)
          i).encode.1 := by
  have hl : (p.labels ++ q.labels).length = 8 := by
    rwa [List.length_append,labelledMinor_length hp,labelledMinor_length hq]
  have hb : ∀ u ∈ p.labels ++ q.labels, u.x < 8 ∧ u.y < 8 := by
    intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · have hh := labelledMinor_label_bounds hp u hu
      exact ⟨hh.1,hh.2.1⟩
    · have hh := labelledMinor_label_bounds hq u hu
      exact ⟨hh.1,hh.2.1⟩
  have hc : Clean ((p.labels ++ q.labels).map (fun u => u.encode.1)) := by
    simpa only [List.map_append,pathMasks] using (labelledHalves_contract_mask hp hq hd).1
  obtain ⟨v,hv,_⟩ := labelAssignment_uniquePerm _ hl hb R hr hc hR
  refine ⟨v,fun i => ?_⟩
  rw [hv,labelAssignment_mask]

end FQHEResearch.ChargedB09
