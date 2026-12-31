import FQHEResearch.ChargedB09ExteriorLower

namespace FQHEResearch.ChargedB09
open Function JainA02GlobalRaise

theorem nonBottom_has_prev {k : ℕ} (b : ShellRow k) (h : 0 < orbit b.val) :
    0 < b.val ∧ b.val-1 ≠ 3 ∧ b.val-1 ≠ 9 := by
  unfold orbit at h
  split_ifs at h <;> omega

/-- Reverse adjacent move is again a legal fixed-h exterior set. -/
theorem reverseMove_valid {k h : ℕ} (T : ExteriorRows k h) (a b : ShellRow k)
    (ha : a ∉ T.val) (hb : b ∈ T.val) (hab : b.val=a.val+1)
    (h3 : a.val ≠ 3) (h9 : a.val ≠ 9) :
    (adjacentMove T.val b a).card = 8 ∧
      (highRows (adjacentMove T.val b a)).card = h := by
  have han : a ∉ T.val.erase b := fun h => ha (Finset.mem_erase.mp h).2
  have he : a.val ≥ 10 ↔ b.val ≥ 10 := by omega
  refine ⟨?_,?_⟩
  · rw [adjacentMove,Finset.card_insert_of_not_mem han,Finset.card_erase_of_mem hb,T.property.1]
  · by_cases hh : 10 ≤ b.val
    · have hh' : 10 ≤ a.val := he.mpr hh
      have hb' : b ∈ highRows T.val := Finset.mem_filter.mpr ⟨hb,hh⟩
      have ha' : a ∉ (highRows T.val).erase b := fun h => ha
        (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1
      have heq : highRows (adjacentMove T.val b a) = insert a ((highRows T.val).erase b) := by
        ext i
        simp only [highRows,adjacentMove,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
        constructor
        · rintro ⟨hi,hhi⟩
          rcases hi with hi|hi
          · exact Or.inl hi
          · exact Or.inr ⟨hi.1,hi.2,hhi⟩
        · rintro (hi|⟨hne,hi,hhi⟩)
          · subst i; exact ⟨Or.inl rfl,hh'⟩
          · exact ⟨Or.inr ⟨hne,hi⟩,hhi⟩
      rw [heq,Finset.card_insert_of_not_mem ha',Finset.card_erase_of_mem hb',T.property.2]
      have hp : 0 < h := by
        rw [← T.property.2]
        exact Finset.card_pos.mpr ⟨b,hb'⟩
      omega
    · have hh' : ¬ 10 ≤ a.val := fun h => hh (he.mp h)
      have heq : highRows (adjacentMove T.val b a) = highRows T.val := by
        ext i
        simp only [highRows,adjacentMove,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
        constructor
        · rintro ⟨hi,hhi⟩
          rcases hi with hi|hi
          · subst i; exact (hh' hhi).elim
          · exact ⟨hi.2,hhi⟩
        · rintro ⟨hi,hhi⟩
          exact ⟨Or.inr ⟨fun h => hh (h ▸ hhi),hi⟩,hhi⟩
      rw [heq,T.property.2]

theorem adjacentMove_inverse {k : ℕ} (S : Finset (ShellRow k)) (a b : ShellRow k)
    (ha : a ∈ S) (hb : b ∉ S) :
    adjacentMove (adjacentMove S a b) b a = S := by
  classical
  have hn : a ≠ b := fun h => hb (h ▸ ha)
  ext i
  simp only [adjacentMove,Finset.mem_insert,Finset.mem_erase]
  by_cases hi : i=a
  · subst i; simp [ha]
  · by_cases hj : i=b
    · subst i; simp [hb,Ne.symm hn]
    · simp [hi,hj]

theorem exteriorEdge_unique_source {k h : ℕ} {S T U : ExteriorRows k h}
    {a b c : ShellRow k} (he : exteriorEdge S.val T.val a b)
    (hf : exteriorEdge U.val T.val c b) : S=U ∧ a=c := by
  obtain ⟨ha,hb,hab,_,_,hT⟩ := he
  obtain ⟨hc,hd,hcb,_,_,hT'⟩ := hf
  have hac : a=c := Fin.ext (by omega)
  subst c
  have hs := adjacentMove_inverse S.val a b ha hb
  have hu := adjacentMove_inverse U.val a b hc hd
  rw [← hT] at hs
  rw [← hT'] at hu
  exact ⟨Subtype.ext (hs.symm.trans hu),rfl⟩

noncomputable def raiseSlotTerm {k h : ℕ} (T : ExteriorRows k h) (i : Fin 8) :
    Promotion.State 7 :=
  let b := exteriorPick T i
  (orbit b.val:ℂ) • Promotion.slater (q:=7) (m:=3) 2
    (update (exteriorRowOp T) i (orbital (level k b.val) (orbit b.val-1)).op)

theorem raiseSlot_zero_of_noedge {k h : ℕ} (T : ExteriorRows k h) (i : Fin 8)
    (hn : ¬ ∃ (S : ExteriorRows k h) (a : ShellRow k),
      exteriorEdge S.val T.val a (exteriorPick T i)) :
    raiseSlotTerm T i = 0 := by
  let b := exteriorPick T i
  have hb : b ∈ T.val := exteriorPick_mem T i
  by_cases hzero : orbit b.val=0
  · simp [raiseSlotTerm,b,hzero]
  · obtain ⟨hp,h3,h9⟩ := nonBottom_has_prev b (by omega)
    let a : ShellRow k := ⟨b.val-1,by have := b.isLt; omega⟩
    have hab : b.val=a.val+1 := by dsimp [a]; omega
    by_cases haT : a ∈ T.val
    · have hz := exteriorSlater_raise_occupied_zero T a b haT hb hab h3 h9 i rfl
      unfold raiseSlotTerm
      change _ • Promotion.slater (q:=7) (m:=3) 2
        (update (exteriorRowOp T) i (orbital (level k b.val) (orbit b.val-1)).op) = 0
      rw [hz,smul_zero]
    · let S : ExteriorRows k h :=
        ⟨adjacentMove T.val b a,reverseMove_valid T a b haT hb hab h3 h9⟩
      have haS : a ∈ S.val := by simp [S,adjacentMove]
      have hbS : b ∉ S.val := by
        have hne : b≠a := fun h => by have he := congrArg Fin.val h; omega
        simp [S,adjacentMove,hne]
      have hT : T.val = adjacentMove S.val a b :=
        (adjacentMove_inverse T.val b a hb haT).symm
      exact (hn ⟨S,a,haS,hbS,hab,h3,h9,hT⟩).elim

theorem raiseSlot_edge_sum {k h : ℕ} (T : ExteriorRows k h) (i : Fin 8) :
    raiseSlotTerm T i = ∑ S : ExteriorRows k h, ∑ a : ShellRow k,
      if exteriorEdge S.val T.val a (exteriorPick T i) then
        (orbit (exteriorPick T i).val:ℂ) • exteriorSlater S else 0 := by
  classical
  by_cases he : ∃ (S : ExteriorRows k h) (a : ShellRow k),
      exteriorEdge S.val T.val a (exteriorPick T i)
  · obtain ⟨S,a,hS⟩ := he
    rw [Finset.sum_eq_single S]
    · rw [Finset.sum_eq_single a]
      · rw [if_pos hS]
        have ha : a ∈ S.val := hS.1
        have hm : a ∈ Set.range (exteriorPick S) := by rw [exteriorPick_range]; exact ha
        obtain ⟨j,hj⟩ := hm
        have hsort := exteriorPick_adjacent S T a (exteriorPick T i) hS j hj
        have hji : exteriorPick T j = exteriorPick T i := by
          conv_lhs => rw [hsort,update_self]
        have hji' : j=i := (exteriorPick_strictMono T).injective hji
        subst j
        change (orbit (exteriorPick T i).val:ℂ) •
          Promotion.slater (q:=7) (m:=3) 2 (update (exteriorRowOp T) i
            (orbital (level k (exteriorPick T i).val) (orbit (exteriorPick T i).val-1)).op) = _
        rw [exteriorSlater_edge_raise S T a (exteriorPick T i) hS i hj]
      · intro a' _ ha'
        exact if_neg (fun h => ha' (exteriorEdge_unique_source h hS).2)
      · simp
    · intro S' _ hn
      apply Finset.sum_eq_zero
      intro a' _
      exact if_neg (fun h => hn (exteriorEdge_unique_source h hS).1)
    · simp
  · rw [raiseSlot_zero_of_noedge T i he]
    symm
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun h => he ⟨S,a,h⟩)

theorem exteriorSlater_raise {k h : ℕ} (hk : k ≤ 14) (T : ExteriorRows k h) :
    globalRaise (exteriorSlater T) =
      ∑ S : ExteriorRows k h, (exteriorUpN S T : ℂ) • exteriorSlater S := by
  unfold exteriorSlater
  have hl (i : Fin 8) : level k (exteriorPick T i).val ≤ 14 := by
    unfold level
    split_ifs <;> omega
  have hi (i : Fin 8) : orbit (exteriorPick T i).val <
      4+2*level k (exteriorPick T i).val := by
    have hb := orbit_level_bound (exteriorPick T i).isLt
    omega
  rw [show exteriorRowOp T = (fun i => (orbital (level k (exteriorPick T i).val)
    (orbit (exteriorPick T i).val)).op) from rfl,slater_raise_orbitals _ _ hl hi]
  change (∑ i : Fin 8, raiseSlotTerm T i) =
    ∑ S : ExteriorRows k h, (exteriorUpN S T : ℂ) • exteriorSlater S
  simp_rw [raiseSlot_edge_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [exteriorPick_sum T (fun b => ∑ a : ShellRow k,
    if exteriorEdge S.val T.val a b then (orbit b.val:ℂ) • exteriorSlater S else 0)]
  have he : (∑ b ∈ T.val, ∑ a : ShellRow k,
      if exteriorEdge S.val T.val a b then (orbit b.val:ℂ) • exteriorSlater S else 0) =
    ∑ b : ShellRow k, ∑ a : ShellRow k,
      if exteriorEdge S.val T.val a b then (orbit b.val:ℂ) • exteriorSlater S else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    apply Finset.sum_eq_zero
    intro a _
    apply if_neg
    intro he
    exact hb (by rw [he.2.2.2.2.2]; simp [adjacentMove])
  rw [he,Finset.sum_comm,exteriorUpN,Nat.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp_all

end FQHEResearch.ChargedB09
