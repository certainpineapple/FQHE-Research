import FQHEResearch.ChargedB05Reader

/-! Explicit exterior minors for the C.2 space at Jastrow degree P+1.
The tail has q rows. Its cardinality is choose (2*m+2) q including
the full wedge when there is only one hole. -/

namespace FQHEResearch.Promotion
open Exciton JainA05LocalRows Polynomial

variable {m q : ℕ}

abbrev LabelsK (m : ℕ) := Fin m ⊕ Fin (m+2)

noncomputable def relabel (m : ℕ) : Fin 2 × Fin (m+1) ≃ LabelsK m :=
  Fintype.equivOfCardEq (by simp [LabelsK]; omega)

noncomputable def core (P : ℕ) : LabelsK m → JainA05LocalRows.Row
  | .inl i => (X^i.val,0)
  | .inr i => (if i.val=m+1 then -C ((P:ℂ)+1)*X^m else 0, X^i.val)

noncomputable def coreTest : LabelsK m → JainA05LocalRows.Row →ₗ[ℂ] ℂ
  | .inl i => Atest i.val
  | .inr i => Btest i.val

theorem core_in (P : ℕ) (i : LabelsK m) : InK P m (core P i) := by
  cases i with
  | inl i =>
    refine ⟨fun d hd => ?_,fun d _ => by simp [core],?_⟩
    · simp [core,coeff_X_pow,show d ≠ i.val by omega]
    · simp [core,coeff_X_pow,show m ≠ i.val by omega]
  | inr i =>
    refine ⟨fun d hd => ?_,fun d hd => ?_,?_⟩
    · simp only [core]
      split
      · rw [neg_mul,coeff_neg,coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero,neg_zero]
      · simp
    · simp [core,coeff_X_pow,show d ≠ i.val by omega]
    · by_cases h : i.val = m+1
      · simp only [core,h,if_true,neg_mul,coeff_neg,coeff_C_mul,coeff_X_pow,mul_one]
      · simp [core,h,Ne.symm h,coeff_X_pow]

theorem core_read (P : ℕ) (i j : LabelsK m) :
    coreTest j (core P i) = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp only [coreTest,core,Atest_apply,Btest_apply,coeff_X_pow,coeff_zero,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false]
  · simp [Fin.ext_iff,eq_comm]
  · split
    · rw [neg_mul,coeff_neg,coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero,neg_zero]
    · simp
  · simp [Fin.ext_iff,eq_comm]

abbrev Index (m q : ℕ) := chargedWedgeIndex (m+1) q

noncomputable def tailRows (P : ℕ) (S : Index m q) : Fin q → JainA05LocalRows.Row :=
  fun i => core P (relabel m (chargedWedgeTuple S i))

noncomputable def tailTest (S : Index m q) : Fin q → JainA05LocalRows.Row →ₗ[ℂ] ℂ :=
  fun i => coreTest (relabel m (chargedWedgeTuple S i))

theorem tail_in (P : ℕ) (S : Index m q) (i : Fin q) : InK P m (tailRows P S i) :=
  core_in P (relabel m (chargedWedgeTuple S i))

theorem tail_read (P : ℕ) (S T : Index m q) :
    (Matrix.of fun i k => tailTest T k (tailRows P S i)).det =
      if S = T then 1 else 0 := by
  simp only [tailTest,tailRows,core_read,(relabel m).injective.eq_iff]
  exact chargedWedgeBasisTensor_eval S T

end FQHEResearch.Promotion
