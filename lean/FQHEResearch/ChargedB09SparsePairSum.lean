import FQHEResearch.ChargedB09SummandBijection

namespace FQHEResearch.ChargedB09

def pairGuard (r : ℕ) (pq : LabelledPath × LabelledPath) : Bool :=
  (pq.1.term.1 &&& pq.2.term.1 == 0) &&
  (pq.2.term.1 % 65536 == 65535 - pq.1.term.1 % 65536) &&
  ((productTerm pq.1.term pq.2.term).1 / 65536 == r)

def allPathPairs (a b : List LabelledPath) : List (LabelledPath × LabelledPath) :=
  a.flatMap fun p => b.map fun q => (p,q)

def selectedPathPairs (k r h j : ℕ) (e : Fin 8 → Fin 18) :
    List (LabelledPath × LabelledPath) :=
  (allPathPairs (labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h)
    (labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j)).filter (pairGuard r)

theorem selectedPathPairs_mem (k r h j : ℕ) (e : Fin 8 → Fin 18)
    (pq : LabelledPath × LabelledPath) :
    pq ∈ selectedPathPairs k r h j e ↔
      pq.1 ∈ labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h ∧
      pq.2 ∈ labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j ∧
      pq.1.term.1 &&& pq.2.term.1 = 0 ∧
      pq.2.term.1 % 65536 == 65535 - pq.1.term.1 % 65536 ∧
      (productTerm pq.1.term pq.2.term).1 / 65536 = r := by
  rcases pq with ⟨p,q⟩
  simp [selectedPathPairs,allPathPairs,pairGuard,List.mem_flatMap,List.mem_map,
    Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem allPathPairs_nodup (a b : List LabelledPath) (ha : a.Nodup) (hb : b.Nodup) :
    (allPathPairs a b).Nodup := by
  unfold allPathPairs
  rw [List.Nodup,List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro p hp
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ hb
    intro q q' h he
    exact h (congrArg Prod.snd he)
  · apply List.Pairwise.imp _ ha
    intro p p' h u hu v hv he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hv
    exact h (congrArg Prod.fst he)

theorem selectedPathPairs_nodup (k r h j : ℕ) (e : Fin 8 → Fin 18) :
    (selectedPathPairs k r h j e).Nodup := by
  unfold selectedPathPairs
  exact List.Pairwise.filter _ (allPathPairs_nodup _ _
    (labelledMinor_nodup _ _ _) (labelledMinor_nodup _ _ _))

noncomputable def selectedRowProbe (r key : ℕ) : ℂ :=
  if key / 65536 = r then 1 else 0

noncomputable def pairValue (pq : LabelledPath × LabelledPath) : ℂ :=
  ((productTerm pq.1.term pq.2.term).2 : ℂ)

private theorem pairing_right_selected (r : ℕ) (p : LabelledPath) (b : List LabelledPath) :
    (p.term.2 : ℂ) *
      pairing (cross (selectedRowProbe r) p.term.1)
        (compatible (65535 - p.term.1 % 65536) (b.map LabelledPath.term)) =
      (b.map fun q => if pairGuard r (p,q) then pairValue (p,q) else 0).sum := by
  rw [pairing_compatible]
  induction b with
  | nil => simp [pairing]
  | cons q b ih =>
    simp only [List.map_cons,pairing,List.sum_cons,mul_add]
    rw [ih]
    congr 1
    by_cases hc : q.term.1 % 65536 == 65535-p.term.1 % 65536
    · by_cases hd : p.term.1 &&& q.term.1 == 0
      · by_cases hr : (p.term.1+q.term.1)/65536 = r
        · by_cases hs : inversions p.term.1 q.term.1 == 0 <;>
            simp [pairGuard,pairValue,productTerm,cross,selectedRowProbe,hc,hd,hr,hs] <;> ring
        · by_cases hs : inversions p.term.1 q.term.1 == 0 <;>
            simp [pairGuard,pairValue,productTerm,cross,selectedRowProbe,hc,hd,hr,hs]
      · simp [pairGuard,cross,hc,hd]
    · simp [pairGuard,hc]

theorem contract_selected_pair_list (r : ℕ) (a b : List LabelledPath) :
    pairing (selectedRowProbe r) (contract (a.map LabelledPath.term) (b.map LabelledPath.term)) =
      ((allPathPairs a b).map fun pq => if pairGuard r pq then pairValue pq else 0).sum := by
  rw [contract_left]
  induction a with
  | nil => rfl
  | cons p a ih =>
    simp only [List.map_cons,pairing,allPathPairs,List.flatMap_cons,List.map_append,List.sum_append]
    rw [ih,pairing_right_selected,List.map_map]
    rfl

private theorem sum_map_filter_if {α : Type*} (l : List α) (p : α → Bool) (f : α → ℂ) :
    (l.map fun x => if p x then f x else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h,ih]

theorem block_selected_pair_list (k r h j : ℕ) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r)
      (block k (halfIndicesA.map (fun i => (e i).val)) (halfIndicesB.map (fun i => (e i).val)) h j) =
      ((selectedPathPairs k r h j e).map pairValue).sum := by
  rw [block_uncompressed,← labelledMinor_exact,← labelledMinor_exact,
    contract_selected_pair_list,sum_map_filter_if]
  rfl

private theorem sum_toFinset_of_nodup {α : Type*} [DecidableEq α]
    (l : List α) (hn : l.Nodup) (f : α → ℂ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have hmem : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.mp h)
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert hmem,ih ht]

noncomputable def selectedPairFinset (k r h j : ℕ) (e : Fin 8 → Fin 18) :
    Finset (LabelledPath × LabelledPath) := by
  classical
  exact (selectedPathPairs k r h j e).toFinset

theorem selectedPairFinset_mem (k r h j : ℕ) (e : Fin 8 → Fin 18)
    (pq : LabelledPath × LabelledPath) :
    pq ∈ selectedPairFinset k r h j e ↔ pq ∈ selectedPathPairs k r h j e := by
  classical
  exact List.mem_toFinset

theorem block_selected_pair_finset (k r h j : ℕ) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r)
      (block k (halfIndicesA.map (fun i => (e i).val)) (halfIndicesB.map (fun i => (e i).val)) h j) =
    ∑ pq ∈ selectedPairFinset k r h j e, pairValue pq := by
  classical
  rw [block_selected_pair_list]
  exact sum_toFinset_of_nodup _ (selectedPathPairs_nodup k r h j e) pairValue

end FQHEResearch.ChargedB09
