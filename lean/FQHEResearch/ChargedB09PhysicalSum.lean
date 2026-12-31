import FQHEResearch.ChargedB09PhysicalTermSign

namespace FQHEResearch.ChargedB09

/-- Two Vandermonde permutations and a row permutation are exactly the
labels of the physical Slater summands. -/
def physicalPermEquiv : ThreePerm ≃ chargedPowerCopies 2 8 × Equiv.Perm (Fin 8) where
  toFun v := (literalCopies v,v.2.2)
  invFun w := (w.1 0,w.1 1,w.2)
  left_inv v := by
    apply Prod.ext
    · simp [literalCopies]
    · apply Prod.ext
      · simp [literalCopies]
      · rfl
  right_inv w := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [literalCopies]
    · rfl

theorem literalCoeff_physicalSummands (k : ℕ) (R : Fin 8 → ℕ) (e : Fin 8 → Fin 18) :
    literalCoeff (literalRows k R) e = ∑ v : ThreePerm, physicalSummand k R e v := by
  let term : chargedPowerCopies 2 8 × Equiv.Perm (Fin 8) → ℂ := fun w =>
    chargedPowerCopySign w.1 * (((Equiv.Perm.sign w.2 : ℤ):ℂ) *
      ∏ i, literalRows k R (w.2 i) (Promotion.input (p:=2) (q:=7) w.1 i) (e i))
  calc
    literalCoeff (literalRows k R) e = ∑ w, term w := by
      rw [literal_expansion,Fintype.sum_prod_type]
    _ = ∑ v : ThreePerm, term (physicalPermEquiv v) :=
      (Equiv.sum_comp physicalPermEquiv term).symm
    _ = _ := rfl

def physicalNonzero (k : ℕ) (R : Fin 8 → ℕ) (e : Fin 8 → Fin 18) (v : ThreePerm) : Prop :=
  ∀ i : Fin 8, literalRows k R (v.2.2 i)
    (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i) ≠ 0

theorem physicalSummand_zero_of_not_nonzero (k : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) (v : ThreePerm) (h : ¬ physicalNonzero k R e v) :
    physicalSummand k R e v = 0 := by
  classical
  unfold physicalNonzero at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  exact physicalSummand_zero_of_entry k R e v i hi

noncomputable def physicalNonzeroSummand (k : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) (v : ThreePerm) : ℂ := by
  classical
  exact if physicalNonzero k R e v then physicalSummand k R e v else 0

/-- The product includes zero local matrix entries in the literal
determinant; removing precisely those terms changes no coefficient. -/
theorem literalCoeff_nonzero_filter (k : ℕ) (R : Fin 8 → ℕ) (e : Fin 8 → Fin 18) :
    literalCoeff (literalRows k R) e =
      ∑ v : ThreePerm, physicalNonzeroSummand k R e v := by
  classical
  rw [literalCoeff_physicalSummands]
  apply Finset.sum_congr rfl
  intro v _
  unfold physicalNonzeroSummand
  by_cases hv : physicalNonzero k R e v
  · rw [if_pos hv]
  · rw [if_neg hv,physicalSummand_zero_of_not_nonzero k R e v hv]

/-- Exact split across the two original high counts. This is an
algebraic partition only; the final sparse enumeration is not assumed. -/
def halfHighA (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) : ℕ :=
  highCount (permLabels k R v halfIndicesA)

def halfHighB (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) : ℕ :=
  highCount (permLabels k R v halfIndicesB)

noncomputable def physicalBlockCoeff (k h j : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) : ℂ := by
  classical
  exact ∑ v : ThreePerm, if physicalNonzero k R e v ∧
    halfHighA k R v = h ∧ halfHighB k R v = j then physicalSummand k R e v else 0

end FQHEResearch.ChargedB09
