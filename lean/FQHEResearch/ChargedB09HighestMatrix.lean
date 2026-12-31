import FQHEResearch.ChargedB09SparseHighest

namespace FQHEResearch.ChargedB09

private theorem pairing_finset_of_nodup (x : ℕ → ℂ) (l : List Term) (hn : l.Nodup) :
    pairing x l = ∑ u ∈ l.toFinset, (u.2:ℂ)*x u.1 := by
  induction l with
  | nil => simp [pairing]
  | cons u l ih =>
    obtain ⟨hu,ht⟩ := List.nodup_cons.mp hn
    have hmem : u ∉ l.toFinset := fun h => hu (List.mem_toFinset.mp h)
    rw [pairing,List.toFinset_cons,Finset.sum_insert hmem,ih ht]

noncomputable def edgeFinset {k h : ℕ} (S : ExteriorRows k h) :
    Finset (ExteriorRows k h × ShellRow k × ShellRow k) := by
  classical
  exact Finset.univ.filter (fun w => exteriorEdge S.val w.1.val w.2.1 w.2.2)

theorem edgeFinset_mem {k h : ℕ} (S : ExteriorRows k h)
    (w : ExteriorRows k h × ShellRow k × ShellRow k) :
    w ∈ edgeFinset S ↔ exteriorEdge S.val w.1.val w.2.1 w.2.2 := by
  classical
  simp [edgeFinset]

/-- Real sparse trans list and the true finite exterior edge sum agree
term for term, without counting an edge twice. -/
theorem trans_pairing_edges (k h : ℕ) (x : ExteriorHilbert k h) (S : ExteriorRows k h) :
    pairing (sparseExteriorVector k h x) (trans k (configWord S.val)) =
      ∑ w ∈ edgeFinset S, (orbit w.2.2.val : ℂ) * (x w.1 / sqrtGauge w.1) := by
  classical
  rw [pairing_finset_of_nodup _ _ (trans_nodup _ _)]
  symm
  refine Finset.sum_bij (fun w _ => (configWord w.1.val,(orbit w.2.2.val : ℤ))) ?_ ?_ ?_ ?_
  · intro w hw
    exact List.mem_toFinset.mpr (exteriorEdge_trans ((edgeFinset_mem S w).mp hw))
  · intro w hw w' hw' he
    have hT : w.1 = w'.1 := Subtype.ext
      (configWord_injective (congrArg Prod.fst he))
    have ha := (edgeFinset_mem S w).mp hw
    have hb := (edgeFinset_mem S w').mp hw'
    rw [← hT] at hb
    obtain ⟨ha',hb'⟩ := exteriorEdge_unique ha hb
    exact Prod.ext hT (Prod.ext ha' hb')
  · intro u hu
    obtain ⟨a,b,ha,hb,hab,h3,h9,hterm⟩ :=
      (trans_configWord_iff S.val u).mp (List.mem_toFinset.mp hu)
    let T : ExteriorRows k h :=
      ⟨adjacentMove S.val a b,adjacentMove_valid S a b ha hb hab h3 h9⟩
    let w : ExteriorRows k h × ShellRow k × ShellRow k := (T,a,b)
    exact ⟨w,(edgeFinset_mem S w).mpr ⟨ha,hb,hab,h3,h9,rfl⟩,hterm.symm⟩
  · intro w _
    rw [sparseExteriorVector_at]
    push_cast <;> rfl

theorem trans_pairing_matrix (k h : ℕ) (x : ExteriorHilbert k h) (S : ExteriorRows k h) :
    pairing (sparseExteriorVector k h x) (trans k (configWord S.val)) =
      ∑ T : ExteriorRows k h, (exteriorUpN S T : ℂ)*(x T / sqrtGauge T) := by
  classical
  rw [trans_pairing_edges]
  unfold edgeFinset
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T _
  rw [Fintype.sum_prod_type,exteriorUpN,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp_all

theorem exteriorUp_pairing (k h : ℕ) (x : ExteriorHilbert k h) (S : ExteriorRows k h) :
    exteriorUpAction k h x S =
      sqrtGauge S * pairing (sparseExteriorVector k h x) (trans k (configWord S.val)) := by
  rw [exterior_up_apply,trans_pairing_matrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  unfold normalizedUp exteriorUpMatrix
  ring

/-- Exactly the user's original sparse Highest predicate follows from
the actual normalized exterior raising kernel, on all natural words. -/
theorem sparseExteriorVector_highest (k h : ℕ) (x : ExteriorHilbert k h)
    (hx : exteriorUpAction k h x = 0) : Highest k (sparseExteriorVector k h x) := by
  intro q
  classical
  by_cases he : ∃ S : ExteriorRows k h, configWord S.val = q
  · obtain ⟨S,hS⟩ := he
    have hh := exteriorUp_pairing k h x S
    rw [hx] at hh
    have hz : sqrtGauge S * pairing (sparseExteriorVector k h x) (trans k (configWord S.val)) = 0 := by
      simpa using hh.symm
    rw [← hS]
    exact (mul_eq_zero.mp hz).resolve_left (sqrtGauge_ne S)
  · exact pairing_trans_outside k h x q he

end FQHEResearch.ChargedB09
