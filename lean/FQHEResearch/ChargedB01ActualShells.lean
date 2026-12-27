import FQHEResearch.ChargedB01ActualLinearCoeff
import FQHEResearch.JainShellCasimir
import FQHEResearch.JainSpinorChartRestriction

namespace FQHEResearch
open Polynomial JainFullShellRows JainSphereChart JainSpherePhysicalRows
open scoped BigOperators

/-- Physical chart restriction of the two coefficient columns. -/
noncomputable def chargedB01ShellChart (m : ℕ) (F : Full m) (x φ : ℝ) : ℂ :=
  ∑ i : Fin (m+2), (F.1 i * rowInput m i.val true x φ +
    F.2 i * rowInput m i.val false x φ)

theorem chargedB01ShellChart_split (m : ℕ) (F : Full m) :
    ∃ f : Lower m, ∃ g : Upper m, ∀ x φ : ℝ,
      chargedB01ShellChart m F x φ =
      chargedB01ShellChart m (JainFullShellRows.lower m f) x φ+
      chargedB01ShellChart m (JainFullShellRows.upper m g) x φ := by
  obtain ⟨f,g,hf,hg⟩ := fullShell_row_decomposition m F
  refine ⟨f,g,?_⟩
  intro x φ
  unfold chargedB01ShellChart
  simp_rw [hf,hg,add_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Actual projection in every LLL orbital at the ORIGINAL effective
flux m. Its trace is the physical Laplacian contraction, so the
upper harmonic shell projects to zero and the lower projects exactly. -/
noncomputable def chargedB01ShellLLLCoeff (m : ℕ) (F : Full m) (j : Fin (m+1)) : ℂ :=
  chargedB01LinearCoeff m true (chargedCoefficientPolynomial F.1) j+
  chargedB01LinearCoeff m false (chargedCoefficientPolynomial F.2) j

theorem chargedB01ShellLLLCoeff_trace (m : ℕ) (F : Full m) (j : Fin (m+1)) :
    ((m:ℂ)+2)*chargedB01ShellLLLCoeff m F j = trace m F j := by
  unfold chargedB01ShellLLLCoeff
  rw [mul_add,chargedB01LinearCoeff_scaled,chargedB01LinearCoeff_scaled]
  simp only [if_pos rfl,Bool.false_eq_true,if_false]
  change (chargedQPAffineU ((m:ℂ)+1) (chargedCoefficientPolynomial F.1)).coeff j.val+
    (chargedCoefficientPolynomial F.2).derivative.coeff j.val = _
  rw [chargedQPAffineU_coeff,coeff_derivative]
  have h1 := chargedCoefficientPolynomial_coeff F.1 j.castSucc
  have h2 := chargedCoefficientPolynomial_coeff F.2 j.succ
  change (chargedCoefficientPolynomial F.1).coeff j.val=F.1 j.castSucc at h1
  change (chargedCoefficientPolynomial F.2).coeff (j.val+1)=F.2 j.succ at h2
  rw [h1,h2]
  unfold trace
  rw [Nat.cast_sub (by omega : j.val≤m+1)]
  push_cast
  ring

theorem chargedB01ShellLLLCoeff_lower (m : ℕ) (f : Lower m) (j : Fin (m+1)) :
    chargedB01ShellLLLCoeff m (JainFullShellRows.lower m f) j = f j := by
  have h := chargedB01ShellLLLCoeff_trace m (JainFullShellRows.lower m f) j
  rw [trace_lower] at h
  push_cast at h
  have hne : ((m:ℂ)+2)≠0 := by exact_mod_cast (show m+2≠0 by omega)
  exact mul_left_cancel₀ hne h

theorem chargedB01ShellLLLCoeff_upper (m : ℕ) (g : Upper m) (j : Fin (m+1)) :
    chargedB01ShellLLLCoeff m (JainFullShellRows.upper m g) j = 0 := by
  have h := chargedB01ShellLLLCoeff_trace m (JainFullShellRows.upper m g) j
  rw [trace_upper] at h
  have hne : ((m:ℂ)+2)≠0 := by exact_mod_cast (show m+2≠0 by omega)
  exact (mul_eq_zero.mp h).resolve_left hne

/-- Exact physical LLL coefficient characterization of the upper shell,
with existence of its full homogeneous generator, not just a count. -/
theorem chargedB01ShellLLLCoeff_zero_iff (m : ℕ) (F : Full m) :
    (∀ j,chargedB01ShellLLLCoeff m F j=0) ↔
      ∃ g : Upper m,JainFullShellRows.upper m g=F := by
  constructor
  · intro h
    refine ⟨upperFrom m F,upperFrom_reconstruct m F ?_⟩
    intro j
    rw [←chargedB01ShellLLLCoeff_trace,h,mul_zero]
  · rintro ⟨g,rfl⟩ j
    exact chargedB01ShellLLLCoeff_upper m g j

end FQHEResearch
