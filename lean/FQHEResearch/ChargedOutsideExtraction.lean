import FQHEResearch.ChargedOrderedRows

namespace FQHEResearch
open MvPolynomial

theorem chargedCollapse_eq_outside {q : ℕ} (i j k l : Fin (q+1))
    (hki : k≠i) (hkj : k≠j) :
    chargedCollapse i j l=k ↔ l=k := by
  by_cases h : l=j
  · subst l
    simp [chargedCollapse,Ne.symm hki,Ne.symm hkj]
  · simp [chargedCollapse,h]

theorem chargedPartial_rename_outside {q : ℕ} (i j k : Fin (q+1))
    (hki : k≠i) (hkj : k≠j) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial k (rename (chargedCollapse i j) p)=
      rename (chargedCollapse i j) (chargedPartial k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedPartial_C]
  | add p r hp hr =>
    simp [chargedPartial_add,hp,hr]
  | mul_X p l hp =>
    simp only [map_mul,rename_X,chargedPartial_mul,chargedPartial_X,hp]
    by_cases h : l=k
    · subst l
      simp [chargedCollapse,hkj]
    · simp [h,chargedCollapse_eq_outside i j k l hki hkj]

theorem chargedRowAt_rename_outside {q : ℕ} (i j k : Fin (q+1))
    (hki : k≠i) (hkj : k≠j) (A B : Polynomial ℂ)
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedRowAt k A B p)=
      chargedRowAt k A B (rename (chargedCollapse i j) p) := by
  simp only [chargedRowAt,map_add,map_mul,chargedLiftRow_rename,
    chargedCollapse,if_neg hkj,chargedPartial_rename_outside i j k hki hkj]

theorem chargedPartial_rowAt_other {q : ℕ} (j k : Fin (q+1)) (hkj : k≠j)
    (A B : Polynomial ℂ) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial j (chargedRowAt k A B p)=chargedRowAt k A B (chargedPartial j p) := by
  simp only [chargedRowAt,chargedPartial_add,chargedPartial_mul,
    chargedPartial_lift_other j k hkj,zero_mul,zero_add,chargedPartial_commute j k p]

noncomputable def chargedPairExtract {q : ℕ} (i j : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  rename (chargedCollapse i j) (chargedPartial j p)

theorem chargedPairExtract_rowAt_outside {q : ℕ} (i j k : Fin (q+1))
    (hki : k≠i) (hkj : k≠j) (A B : Polynomial ℂ)
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPairExtract i j (chargedRowAt k A B p)=
      chargedRowAt k A B (chargedPairExtract i j p) := by
  simp only [chargedPairExtract,chargedPartial_rowAt_other j k hkj,
    chargedRowAt_rename_outside i j k hki hkj]

theorem chargedPairExtract_rows_outside {a q : ℕ} (κ : ℂ)
    (i j : Fin (q+1)) (r : Fin (q+1)→Fin 2 × Fin a)
    (l : List (Fin (q+1))) (hl : ∀ k∈l,k≠i∧k≠j)
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPairExtract i j (chargedRowsApply κ r l p)=
      chargedRowsApply κ r l (chargedPairExtract i j p) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have hk := hl k (List.mem_cons_self)
    have hl' : ∀ z∈l,z≠i∧z≠j := fun z hz=>hl z (List.mem_cons_of_mem _ hz)
    simp only [chargedRowsApply,chargedBasisRowAt,
      chargedPairExtract_rowAt_outside i j k hk.1 hk.2,ih hl']

theorem chargedRowsApply_append {a q : ℕ} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l m : List (Fin (q+1)))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowsApply κ r (l++m) p=
      chargedRowsApply κ r l (chargedRowsApply κ r m p) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append,chargedRowsApply,ih]

theorem chargedPairExtract_ordered_pair {a q : ℕ} (κ : ℂ)
    (i j : Fin (q+1)) (r : Fin (q+1)→Fin 2 × Fin a)
    (outside : List (Fin (q+1))) (hOutside : ∀ k∈outside,k≠i∧k≠j)
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPairExtract i j (chargedRowsApply κ r (outside++[i,j]) p)=
      chargedRowsApply κ r outside
        (chargedPairExtract i j (chargedBasisRowAt κ i (r i)
          (chargedBasisRowAt κ j (r j) p))) := by
  rw [chargedRowsApply_append,chargedPairExtract_rows_outside κ i j r outside hOutside]
  rfl

end FQHEResearch
