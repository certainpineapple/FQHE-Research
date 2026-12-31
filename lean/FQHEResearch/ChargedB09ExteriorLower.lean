import FQHEResearch.ChargedB09ExteriorSlater
import Mathlib.Data.Fintype.Powerset

namespace FQHEResearch.ChargedB09
open Function JainA02RelativeIdeal

theorem nonTop_has_adjacent {k : ℕ} (a : ShellRow k)
    (h : orbit a.val < 3+2*level k a.val) :
    a.val ≠ 3 ∧ a.val ≠ 9 ∧ a.val+1 < 14+2*k := by
  have ha := a.isLt
  unfold orbit level at h
  split_ifs at h <;> omega

/-- An edge's new row and target configuration are uniquely fixed by
its old row. This avoids multiplicity when summing the matrix. -/
theorem exteriorEdge_unique_target {k h : ℕ} {S T U : ExteriorRows k h}
    {a b c : ShellRow k} (he : exteriorEdge S.val T.val a b)
    (hf : exteriorEdge S.val U.val a c) : T=U ∧ b=c := by
  obtain ⟨_,_,hab,_,_,hT⟩ := he
  obtain ⟨_,_,hac,_,_,hU⟩ := hf
  have hbc : b=c := Fin.ext (hab.trans hac.symm)
  subst c
  exact ⟨Subtype.ext (hT.trans hU.symm),rfl⟩

noncomputable def lowerSlotTerm {k h : ℕ} (S : ExteriorRows k h) (i : Fin 8) :
    Promotion.State 7 :=
  let a := exteriorPick S i
  ((3+2*level k a.val-orbit a.val : ℕ):ℂ) •
    Promotion.slater (q:=7) (m:=3) 2
      (update (exteriorRowOp S) i (orbital (level k a.val) (orbit a.val+1)).op)

theorem lowerSlot_zero_of_noedge {k h : ℕ} (S : ExteriorRows k h) (i : Fin 8)
    (hn : ¬ ∃ (T : ExteriorRows k h) (b : ShellRow k),
      exteriorEdge S.val T.val (exteriorPick S i) b) :
    lowerSlotTerm S i = 0 := by
  let a := exteriorPick S i
  have ha : a ∈ S.val := exteriorPick_mem S i
  have hbnd := orbit_level_bound a.isLt
  by_cases htop : orbit a.val = 3+2*level k a.val
  · have hz : 3+2*level k a.val-orbit a.val=0 := by omega
    simp [lowerSlotTerm,a,hz,htop]
  · have hlt : orbit a.val < 3+2*level k a.val := by omega
    obtain ⟨h3,h9,hb⟩ := nonTop_has_adjacent a hlt
    let b : ShellRow k := ⟨a.val+1,hb⟩
    have hab : b.val=a.val+1 := rfl
    by_cases hbS : b ∈ S.val
    · have hz := exteriorSlater_lower_occupied_zero S a b ha hbS hab h3 h9 i rfl
      unfold lowerSlotTerm
      change _ • Promotion.slater (q:=7) (m:=3) 2
        (update (exteriorRowOp S) i (orbital (level k a.val) (orbit a.val+1)).op) = 0
      rw [hz,smul_zero]
    · let T : ExteriorRows k h :=
        ⟨adjacentMove S.val a b,adjacentMove_valid S a b ha hbS hab h3 h9⟩
      exact (hn ⟨T,b,ha,hbS,hab,h3,h9,rfl⟩).elim

/-- The exact physical single-row lowering term equals the sparse
exterior edge sum. Top rows and duplicate rows both contribute zero. -/
theorem lowerSlot_edge_sum {k h : ℕ} (S : ExteriorRows k h) (i : Fin 8) :
    lowerSlotTerm S i = ∑ T : ExteriorRows k h, ∑ b : ShellRow k,
      if exteriorEdge S.val T.val (exteriorPick S i) b then
        ((3+2*level k (exteriorPick S i).val-orbit (exteriorPick S i).val : ℕ):ℂ) •
          exteriorSlater T else 0 := by
  classical
  by_cases he : ∃ (T : ExteriorRows k h) (b : ShellRow k),
      exteriorEdge S.val T.val (exteriorPick S i) b
  · obtain ⟨T,b,hT⟩ := he
    rw [Finset.sum_eq_single T]
    · rw [Finset.sum_eq_single b]
      · rw [if_pos hT]
        change ((3+2*level k (exteriorPick S i).val-orbit (exteriorPick S i).val : ℕ):ℂ) •
          Promotion.slater (q:=7) (m:=3) 2 (update (exteriorRowOp S) i
            (orbital (level k (exteriorPick S i).val) (orbit (exteriorPick S i).val+1)).op) = _
        rw [exteriorSlater_edge_lower S T (exteriorPick S i) b hT i rfl]
      · intro b' _ hb'
        exact if_neg (fun h => hb' (exteriorEdge_unique_target h hT).2)
      · simp
    · intro T' _ hne
      apply Finset.sum_eq_zero
      intro b' _
      exact if_neg (fun h => hne (exteriorEdge_unique_target h hT).1)
    · simp
  · rw [lowerSlot_zero_of_noedge S i he]
    symm
    apply Finset.sum_eq_zero
    intro T _
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun h => he ⟨T,b,h⟩)

/-- Sum over the sorted rows is the sum over the actual occupied set. -/
theorem exteriorPick_sum {k h : ℕ} {A : Type*} [AddCommMonoid A]
    (S : ExteriorRows k h) (f : ShellRow k → A) :
    ∑ i : Fin 8, f (exteriorPick S i) = ∑ a ∈ S.val, f a := by
  classical
  refine Finset.sum_bij (fun i _ => exteriorPick S i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact exteriorPick_mem S i
  · intro i _ j _ he
    exact (exteriorPick_strictMono S).injective he
  · intro a ha
    have hm : a ∈ Set.range (exteriorPick S) := by rw [exteriorPick_range]; exact ha
    obtain ⟨i,hi⟩ := hm
    exact ⟨i,Finset.mem_univ i,hi⟩

/-- Genuine lowering intertwiner on each exterior basis vector: the
right-hand side uses the actual finite exterior lowering matrix. -/
theorem exteriorSlater_lower {k h : ℕ} (hk : k ≤ 14) (S : ExteriorRows k h) :
    clusterLower 17 Finset.univ (exteriorSlater S) =
      ∑ T : ExteriorRows k h, (exteriorDownN T S : ℂ) • exteriorSlater T := by
  unfold exteriorSlater
  have hl (i : Fin 8) : level k (exteriorPick S i).val ≤ 14 := by
    unfold level
    split_ifs <;> omega
  have hi (i : Fin 8) : orbit (exteriorPick S i).val <
      4+2*level k (exteriorPick S i).val := by
    have hb := orbit_level_bound (exteriorPick S i).isLt
    omega
  rw [show exteriorRowOp S = (fun i => (orbital (level k (exteriorPick S i).val)
    (orbit (exteriorPick S i).val)).op) from rfl,slater_lower_orbitals _ _ hl hi]
  change (∑ i : Fin 8, lowerSlotTerm S i) =
    ∑ T : ExteriorRows k h, (exteriorDownN T S : ℂ) • exteriorSlater T
  simp_rw [lowerSlot_edge_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [exteriorPick_sum S (fun a => ∑ b : ShellRow k,
    if exteriorEdge S.val T.val a b then
      ((3+2*level k a.val-orbit a.val : ℕ):ℂ) • exteriorSlater T else 0)]
  have he : (∑ a ∈ S.val, ∑ b : ShellRow k,
      if exteriorEdge S.val T.val a b then
        ((3+2*level k a.val-orbit a.val : ℕ):ℂ) • exteriorSlater T else 0) =
      ∑ a : ShellRow k, ∑ b : ShellRow k,
      if exteriorEdge S.val T.val a b then
        ((3+2*level k a.val-orbit a.val : ℕ):ℂ) • exteriorSlater T else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun h => ha h.1)
  rw [he,exteriorDownN, Nat.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp_all

end FQHEResearch.ChargedB09
