import FQHEResearch.LaughlinE03Shuffle

/-! Rigidity of the interleaving. Take the first column assigned to
a wrong row. In the corresponding family the power code must decrease. -/

namespace FQHEResearch.LaughlinE03
open Sum

variable {s a : ℕ}

structure Admissible (e : Fin s ⊕ Fin a ≃ Fin (s+a)) : Prop where
  top : ∀ r : Fin s, r.val ≤ (e (inl r)).val
  bot : ∀ i : Fin a, i.val ≤ (e (inr i)).val

theorem rigid (u : Fin a → ℕ) (hu : Monotone u) (hb : ∀ i, u i ≤ s)
    (e : Fin s ⊕ Fin a ≃ Fin (s+a)) (he : Admissible e)
    (ht : code a (heights s u) ≤ code a (topShift e))
    (hd : code s u ≤ code s (botShift e)) : e = shuffle u hb hu := by
  let E := shuffle u hb hu
  have fix (x : Fin s ⊕ Fin a) : e x = E x := by
    induction x using (measure fun y => (e y).val).wf.induction with
    | h x ih =>
      have prev (y) (hy : (E y).val < (e x).val) : e y = E y := by
        have hk := ih (e.symm (E y)) (show (e (e.symm (E y))).val < (e x).val by simpa)
        rw [e.apply_symm_apply] at hk
        exact (congrArg e (E.injective hk)).trans (e.apply_symm_apply _)
      cases x with
      | inl r =>
        have h (l : Fin s) (hl : l.val + heights s u l < r.val + topShift e r) :
            topShift e l = heights s u l := by
          rw [topShift, Nat.add_sub_of_le (he.top r)] at hl
          rw [topShift, prev (inl l) hl]
          exact Nat.add_sub_cancel_left _ _
        have hk := code_rigid (heights_mono s u) (heights_bound u) ht r h
        apply Fin.ext
        change (e (inl r)).val = r.val + heights s u r
        rw [← hk, topShift, Nat.add_sub_of_le (he.top r)]
      | inr i =>
        have h (l : Fin a) (hl : l.val + u l < i.val + botShift e i) :
            botShift e l = u l := by
          rw [botShift, Nat.add_sub_of_le (he.bot i)] at hl
          rw [botShift, prev (inr l) hl]
          exact Nat.add_sub_cancel_left _ _
        have hk := code_rigid hu hb hd i h
        apply Fin.ext
        change (e (inr i)).val = i.val + u i
        rw [← hk, botShift, Nat.add_sub_of_le (he.bot i)]
  exact Equiv.ext fix

end FQHEResearch.LaughlinE03