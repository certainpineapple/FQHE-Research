import FQHEResearch.ChargedB02QHIntegral

/-! Filling the lower shell at any parity. The covectors read out the lower
coefficients and the coefficients of B = G − X F in the upper quotient.
This keeps the B.8 row normalization, including its upper endpoint. -/

namespace FQHEResearch.ManyHoles
open scoped BigOperators

abbrev Slot (d : ℕ) := Fin d ⊕ Fin (d+2)
abbrev Label (d : ℕ) := Fin 2 × Fin (d+1)

variable {d : ℕ}

noncomputable def row : Slot d → Label d → ℂ :=
  Sum.elim chargedB02LowRow chargedB02HighRow

noncomputable def dual : Slot d → Label d → ℂ :=
  Sum.elim (fun i r => if r = (0,i.castSucc) then 1 else 0)
    (fun k r =>
      if r.1 = 0 then if r.2.val+1 = k.val then -1 else 0
      else if r.2.val = k.val then 1 else 0)

theorem low_dual (i : Fin d) (j : Slot d) :
    (∑ r, chargedB02LowRow i r * dual j r) = if Sum.inl i = j then 1 else 0 := by
  rw [chargedB02LowRow_covector]
  cases j with
  | inl l => simp [dual]
  | inr k =>
    simp [dual]
    split <;> simp

theorem high_dual (i : Fin (d+2)) (j : Slot d) :
    (∑ r, chargedB02HighRow (d:=d) i r * dual j r) = if Sum.inr i = j then 1 else 0 := by
  classical
  unfold chargedB02HighRow
  by_cases hi : i.val < d+1
  · simp only [dif_pos hi,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    cases j with
    | inl k => simp [dual]
    | inr k =>
      have he : i.val = k.val ↔ i = k := Fin.ext_iff.symm
      simp [dual,he]
  · simp only [dif_neg hi,ite_mul,neg_one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have he : i.val = d+1 := by omega
    cases j with
    | inl l =>
      have hne : Fin.last d ≠ l.castSucc := fun hl => (Ne.symm l.isLt.ne) (congrArg Fin.val hl)
      simp [dual,hne]
    | inr k =>
      have hk : d+1 = k.val ↔ i = k := he ▸ Fin.ext_iff.symm
      simp [dual,hk]
      split <;> simp

theorem row_dual (i j : Slot d) :
    (∑ r, row i r * dual j r) = if i = j then 1 else 0 := by
  cases i with
  | inl k => exact low_dual k j
  | inr k => exact high_dual k j

variable {b N : ℕ}

noncomputable def occupied (e : Fin N ≃ Fin d ⊕ Fin b) (S : chargedB02HighIndex b (d+2)) :
    Fin N → Slot d := (Sum.map id (chargedB02HighTuple S)) ∘ e

theorem occupied_injective (e : Fin N ≃ Fin d ⊕ Fin b)
    (S : chargedB02HighIndex b (d+2)) :
    Function.Injective (occupied e S) := by
  apply Function.Injective.comp _ e.injective
  intro i j
  cases i <;> cases j <;> simp [(chargedB02HighTuple_injective S).eq_iff]

theorem high_mem (e : Fin N ≃ Fin d ⊕ Fin b) (S : chargedB02HighIndex b (d+2))
    (t : Fin (d+2)) :
    (∃ i, occupied e S i = Sum.inr t) ↔ t ∈ S.val := by
  rw [←chargedB02HighTuple_image S]
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold occupied at hi
    simp only [Function.comp_apply] at hi
    cases he : e i with
    | inl j => simp [he] at hi
    | inr j => exact ⟨j,by simpa [he] using hi⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e.symm (.inr j),by simp [occupied]⟩

end FQHEResearch.ManyHoles
