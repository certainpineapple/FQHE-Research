import FQHEResearch.ChargedB02QHSphere

/-! B.4 at effective flux three. Use the B.8 multiplication rows for
the four lower orbitals and arbitrary lifts of the six B monomials.
A change of lift adds a lower row and has a contragredient dual. -/

namespace FQHEResearch.ChargedB06.Shell

abbrev Slot := Fin 2 × Fin 5
abbrev Orbital := Fin 4 ⊕ Fin 6
abbrev Lift := Fin 6 → Fin 4 → ℂ

noncomputable def lowDual (j : Fin 4) (t : Slot) : ℂ :=
  if t = (0, j.castSucc) then 1 else 0

noncomputable def highDual (k : Fin 6) (t : Slot) : ℂ :=
  if t.1 = 0 then (if t.2.val+1 = k.val then -1 else 0)
  else (if t.2.val = k.val then 1 else 0)

theorem base_low (i : Fin 4) (j : Orbital) :
    (∑ t, chargedB02LowRow i t * Sum.elim lowDual highDual j t) =
      if Sum.inl i = j then 1 else 0 := by
  rw [chargedB02LowRow_covector]
  cases j with
  | inl j => simp [lowDual]
  | inr k => simp [highDual]; split <;> simp

theorem base_high (i : Fin 6) (j : Orbital) :
    (∑ t, chargedB02HighRow (d := 4) i t * Sum.elim lowDual highDual j t) =
      if Sum.inr i = j then 1 else 0 := by
  unfold chargedB02HighRow
  split
  next hi =>
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    cases j <;> simp [lowDual, highDual, Fin.val_inj]
  next hi =>
    simp only [ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h : i.val = 5 := by omega
    cases j with
    | inl j =>
      have hn : Fin.last 4 ≠ j.castSucc := by
        intro he
        have := congrArg Fin.val he
        simp only [Fin.val_last, Fin.coe_castSucc] at this
        omega
      simp [lowDual]
      exact hn
    | inr k =>
      simp only [Sum.elim_inr, highDual, if_pos rfl, Fin.val_last, Sum.inr.injEq]
      by_cases he : i = k
      · subst k; simp [h]
      have hk : 5 ≠ k.val := by omega
      simp [hk, he]

noncomputable def row (C : Lift) : Orbital → Slot → ℂ
  | .inl i => chargedB02LowRow i
  | .inr i => fun t => chargedB02HighRow (d := 4) i t +
      ∑ j, C i j * chargedB02LowRow j t

noncomputable def dual (C : Lift) : Orbital → Slot → ℂ
  | .inl j => fun t => lowDual j t - ∑ k, C k j * highDual k t
  | .inr j => highDual j

theorem low_dual (C : Lift) (i : Fin 4) (j : Orbital) :
    (∑ t, chargedB02LowRow i t * dual C j t) = if Sum.inl i = j then 1 else 0 := by
  rw [chargedB02LowRow_covector]
  cases j with
  | inl j =>
    have hm (k : Fin 6) : highDual k (0, i.castSucc) = -highDual k (1, i.succ) := by
      simp [highDual]; split <;> simp
    simp [dual, lowDual, hm, mul_neg, Finset.sum_neg_distrib]
  | inr k => simp [dual, highDual]; split <;> simp

theorem duality (C : Lift) (i j : Orbital) :
    (∑ t, row C i t * dual C j t) = if i = j then 1 else 0 := by
  cases i with
  | inl i => exact low_dual C i j
  | inr i =>
    simp only [row, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
    simp only [← Finset.mul_sum, low_dual]
    cases j with
    | inr j => simpa [dual] using base_high i (.inr j)
    | inl j =>
      have hl : (∑ t, chargedB02HighRow (d := 4) i t * lowDual j t) = 0 := by
        simpa using base_high i (.inl j)
      have hh (k : Fin 6) : (∑ t, chargedB02HighRow (d := 4) i t * highDual k t) =
          if i=k then 1 else 0 := by simpa using base_high i (.inr k)
      simp only [dual, mul_sub, Finset.sum_sub_distrib, hl, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 6)))]
      simp_rw [mul_left_comm (chargedB02HighRow (d := 4) i _) (C _ j)]
      simp [← Finset.mul_sum, hh]

end FQHEResearch.ChargedB06.Shell
