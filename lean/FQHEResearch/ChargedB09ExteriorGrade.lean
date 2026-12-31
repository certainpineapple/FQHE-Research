import FQHEResearch.ChargedB09ExteriorSlater

namespace FQHEResearch.ChargedB09

theorem jastrow_input_sum (π : chargedPowerCopies 2 8) :
    (∑ i : Fin 8, (Promotion.input (p:=2) (q:=7) π i).val) = 56 := by
  change (∑ i : Fin 8, ∑ f : Fin 2, (π f i).val) = 56
  rw [Finset.sum_comm]
  have he (f : Fin 2) : (∑ i : Fin 8, (π f i).val) = 28 := by
    rw [Equiv.sum_comp (π f) Fin.val]
    decide +kernel
  simp only [he] <;> decide +kernel

/-- Each nonzero physical determinant coefficient lies on the original
angular diagonal: total exponent + total shell level = 56 + total
orbital indices. This is the exact degree/weight gauge of X.22. -/
theorem orbital_slater_grade_zero (L I : Fin 8 → ℕ) (e : Fin 8 → Fin 18)
    (h : (∑ i, (e i).val) + (∑ i, L i) ≠ 56 + (∑ i, I i)) :
    literalCoeff (fun i => (orbital (L i) (I i)).op) e = 0 := by
  rw [literal_expansion]
  apply Finset.sum_eq_zero
  intro π _
  apply Finset.sum_eq_zero
  intro σ _
  have hp : (∏ i : Fin 8, (orbital (L (σ i)) (I (σ i))).op
      (Promotion.input (p:=2) (q:=7) π i) (e i)) = 0 := by
    by_contra hn
    have hg (i : Fin 8) : (e i).val + L (σ i) =
        (Promotion.input (p:=2) (q:=7) π i).val + I (σ i) := by
      by_contra he
      apply hn
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [orbital_entry,if_neg he]
    have hs : (∑ i : Fin 8, ((e i).val + L (σ i))) =
        ∑ i : Fin 8, ((Promotion.input (p:=2) (q:=7) π i).val + I (σ i)) :=
      Finset.sum_congr rfl (fun i _ => hg i)
    simp only [Finset.sum_add_distrib] at hs
    rw [Equiv.sum_comp σ L,Equiv.sum_comp σ I,jastrow_input_sum π] at hs
    exact h hs
  rw [hp,mul_zero,mul_zero]

noncomputable def exteriorLevelSum {k h : ℕ} (S : ExteriorRows k h) : ℕ :=
  ∑ i : Fin 8, level k (exteriorPick S i).val

noncomputable def exteriorOrbitSum {k h : ℕ} (S : ExteriorRows k h) : ℕ :=
  ∑ i : Fin 8, orbit (exteriorPick S i).val

/-- The input grade required for a spin-L highest weight. No extra
normalization or cutoff is introduced. -/
def ExteriorGrade {k h : ℕ} (S : ExteriorRows k h) (L : ℕ) : Prop :=
  exteriorOrbitSum S + L = 12 + exteriorLevelSum S

noncomputable instance {k h : ℕ} (S : ExteriorRows k h) (L : ℕ) :
    Decidable (ExteriorGrade S L) := by unfold ExteriorGrade; infer_instance

theorem exteriorSlater_grade_zero {k h : ℕ} (S : ExteriorRows k h)
    (e : Fin 8 → Fin 18) (L : ℕ)
    (he : (∑ i, (e i).val) + L = 68) (hn : ¬ ExteriorGrade S L) :
    MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val)) (exteriorSlater S) = 0 := by
  unfold exteriorSlater
  rw [literal_coeff]
  apply orbital_slater_grade_zero
  change (∑ i, (e i).val) + exteriorLevelSum S ≠ 56 + exteriorOrbitSum S
  intro h
  apply hn
  unfold ExteriorGrade
  omega

end FQHEResearch.ChargedB09
