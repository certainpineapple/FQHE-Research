import FQHEResearch.ChargedB09PermMasks
import FQHEResearch.ChargedB09LiteralGuard
import FQHEResearch.ChargedB09OrderedChoices

namespace FQHEResearch.ChargedB09

def permLabels (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) (is : List (Fin 8)) :
    List TripleLabel := is.map (literalTripleLabel k R v)

theorem permLabels_masks (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm)
    (is : List (Fin 8)) :
    (permLabels k R v is).map (fun u => u.encode.1) = permMasks R v is := by
  unfold permLabels permMasks
  rw [List.map_map]
  apply congrArg (fun f => is.map f)
  funext i
  exact label_encode_slots (literalTripleLabel k R v i) (v.1 i).isLt (v.2.1 i).isLt

theorem permHalf_inOrder (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm)
    (e : Fin 8 → Fin 18) (is : List (Fin 8))
    (hr : ∀ i ∈ is, R (v.2.2 i) < 14+2*k)
    (hn : ∀ i ∈ is,
      literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i) ≠ 0) :
    LocalInOrder k (is.map (fun i => (e i).val)) (permLabels k R v is) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    change literalTripleLabel k R v i ∈ labelledColumn k (e i).val
      (decide (10 ≤ (literalTripleLabel k R v i).row)) ∧ LocalInOrder k
      (is.map (fun i => (e i).val)) (permLabels k R v is)
    refine ⟨?_,ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))⟩
    apply (literalTripleLabel_column_iff k R v e i _ ?_).mpr (hn i List.mem_cons_self)
    change if decide (10 ≤ R (v.2.2 i)) then
      10 ≤ R (v.2.2 i) ∧ R (v.2.2 i) < 14+2*k else R (v.2.2 i) < 10
    by_cases hi : 10 ≤ R (v.2.2 i)
    · simpa [hi] using hr i List.mem_cons_self
    · simp [hi,show R (v.2.2 i) < 10 by omega]

/-- Inverse half construction from *actual nonzero physical matrix
entries*, with precisely the original requested high count. -/
theorem permHalf_retained (k : ℕ) (R : Fin 8 → ℕ) (hR : Function.Injective R)
    (v : ThreePerm) (e : Fin 8 → Fin 18) (is : List (Fin 8)) (h : ℕ)
    (hd : is.reverse.Nodup)
    (hr : ∀ i ∈ is, R (v.2.2 i) < 14+2*k)
    (hn : ∀ i ∈ is,
      literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i) ≠ 0)
    (hh : highCount (permLabels k R v is) = h) :
    ∃ p ∈ labelledMinor k (is.map (fun i => (e i).val)) h,
      p.labels = permLabels k R v is.reverse := by
  have hl := permHalf_inOrder k R v e is hr hn
  have he : (permLabels k R v is).reverse = permLabels k R v is.reverse := by
    simp only [permLabels,List.map_reverse]
  have hc : Clean ((permLabels k R v is).reverse.map (fun u => u.encode.1)) := by
    rw [he,permLabels_masks]
    exact permMasks_clean hR v _ hd
  obtain ⟨p,hp,hpl⟩ := localInOrder_retained k _ _ h hl hh hc
  exact ⟨p,hp,hpl.trans he⟩

private theorem clean_append_disjoint (a b : List ℕ) (hc : Clean (a++b)) :
    Clean a ∧ Clean b ∧ a.sum &&& b.sum = 0 := by
  induction a with
  | nil => exact ⟨trivial,hc,by simp⟩
  | cons t a ih =>
    rw [List.cons_append,Clean] at hc
    obtain ⟨ha,hb,hd⟩ := ih hc.2
    have ht : ∀ y ∈ a, t &&& y = 0 := fun y hy =>
      hc.1 y (List.mem_append.mpr (Or.inl hy))
    have htb : t &&& b.sum = 0 := (clean_head t b hb).mpr fun y hy =>
      hc.1 y (List.mem_append.mpr (Or.inr hy))
    rw [Clean,List.sum_cons,join_left ((clean_head t a ha).mpr ht)]
    exact ⟨⟨ht,ha⟩,hb,htb,hd⟩

/-- A guarded physical determinant term yields two retained paths,
satisfying the exact contract guards and selected original row word. -/
theorem selectedPerm_retained (k r : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (v : ThreePerm) (e : Fin 8 → Fin 18) (h j : ℕ)
    (hn : ∀ i : Fin 8,
      literalRows k (selectedRow k r hlen) (v.2.2 i)
        (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i) ≠ 0)
    (hh : highCount (permLabels k (selectedRow k r hlen) v halfIndicesA) = h)
    (hj : highCount (permLabels k (selectedRow k r hlen) v halfIndicesB) = j) :
    ∃ p ∈ labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h,
      ∃ q ∈ labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j,
        p.labels = permLabels k (selectedRow k r hlen) v halfIndicesA.reverse ∧
        q.labels = permLabels k (selectedRow k r hlen) v halfIndicesB.reverse ∧
        p.term.1 &&& q.term.1 = 0 ∧
        q.term.1 % 65536 == 65535 - p.term.1 % 65536 ∧
        (productTerm p.term q.term).1 / 65536 = r := by
  let R := selectedRow k r hlen
  have hR := selectedRow_injective k r hlen
  have hb (i : Fin 8) : R (v.2.2 i) < 14+2*k :=
    ((occupied_mem_bit k r _).mp (selectedRow_mem k r hlen (v.2.2 i))).1
  obtain ⟨p,hp,hpl⟩ := permHalf_retained k R hR v e halfIndicesA h
    (by decide +kernel) (fun i _ => hb i) (fun i _ => hn i) hh
  obtain ⟨q,hq,hql⟩ := permHalf_retained k R hR v e halfIndicesB j
    (by decide +kernel) (fun i _ => hb i) (fun i _ => hn i) hj
  have hs : pathMasks p ++ pathMasks q = permMasks R v joinedIndices := by
    simp only [pathMasks,hpl,hql,permLabels_masks,permMasks,joinedIndices,List.map_append]
  have hc : Clean (pathMasks p ++ pathMasks q) := by
    rw [hs]
    exact permMasks_clean hR v _ joinedIndices_nodup
  have hd := (clean_append_disjoint _ _ hc).2.2
  have hsum := (labelledMinor_mask_sum_clean hp).1
  have hsum' := (labelledMinor_mask_sum_clean hq).1
  have hd' : p.term.1 &&& q.term.1 = 0 := by rwa [hsum,hsum']
  have he := (labelledHalves_contract_mask hp hq hd').2.1
  rw [hs] at he
  refine ⟨p,hp,q,hq,hpl,hql,hd',?_,?_⟩
  · apply (labelledHalves_contract_mask hp hq hd').2.2.mpr
    rw [he]
    exact permMasks_low16 hR v _ joinedIndices_nodup joinedIndices_all
  · rw [he]
    exact permMasks_rowWord k r hlen hr v _ joinedIndices_nodup joinedIndices_all

end FQHEResearch.ChargedB09
