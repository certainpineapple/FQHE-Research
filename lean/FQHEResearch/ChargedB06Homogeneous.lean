import FQHEResearch.ChargedB06Radial

/-! The total homogeneous components still satisfy every local
residual condition, since each relative ideal has homogeneous
generators. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06.Radial
open JainA02RelativeIdeal JainA05LocalKernel JainA02OffsetScaling JainA02HighestWeightDegree

variable {n : ℕ}

theorem scale_all (v : P n) : scale v = offsetScale Finset.univ v := by
  induction v using MvPolynomial.induction_on with
  | C c => simp [scale, offsetScale]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul (offsetScale _), ha, scale_X]
    simp [offsetScale]

theorem height_part (v : P n) (d : ℕ) (hn : (scale v).coeff d ≠ 0) :
    height ((scale v).coeff d) = d := by
  apply height_of_scale hn
  rw [scale_all, scale_all]
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_C_mul_X_pow]
  ext a
  rw [scale_coeff_coeff, scale_coeff_coeff]
  by_cases h : j = d
  · subst j
    by_cases hh : subsetDegree Finset.univ a = d <;> simp [scale_coeff_coeff,hh]
  · by_cases he : subsetDegree Finset.univ a = j
    · simp [he,h]
    · simp [he,h]

theorem part_relative (S : Finset (Fin (n+1))) (o : Fin (n+1)) {c : ℕ} {v : P n}
    (hv : v ∈ relativeIdeal o S c) : ∀ d, (scale v).coeff d ∈ relativeIdeal o S c := by
  classical
  unfold relativeIdeal at hv ⊢
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    intro d
    have he : scale (relativeGenerator o S w) =
        Polynomial.C (relativeGenerator o S w) * Polynomial.X^c := by
      simpa [relativeGenerator, diff] using
        scale_prod (fun j => (w j).val) (fun _ => o) (fun _ => 1)
    rw [he,Polynomial.coeff_C_mul_X_pow]
    split
    · exact Ideal.subset_span ⟨w,rfl⟩
    · exact Ideal.zero_mem _
  | zero => intro d; rw [map_zero,Polynomial.coeff_zero]; exact Ideal.zero_mem _
  | add v w _ _ hv hw =>
    intro d
    rw [map_add,Polynomial.coeff_add]
    exact Ideal.add_mem _ (hv d) (hw d)
  | smul r v _ hv =>
    intro d
    rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
    exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hv i.2))

theorem part_residual {v : P n} (hv : Residual v) (d : ℕ) :
    Residual ((scale v).coeff d) := by
  refine ⟨?_, fun S o h ho => part_relative S o (hv.cluster3 S o h ho) d,
    fun S o h ho => part_relative S o (hv.cluster4 S o h ho) d,
    fun S o h ho => part_relative S o (hv.cluster5 S o h ho) d⟩
  intro σ
  have he : scale (rename σ v) = (scale v).map (rename σ).toRingHom := by
    clear hv
    induction v using MvPolynomial.induction_on with
    | C c => simp [scale_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha => simp [map_mul, scale_X, ha]
  rw [hv.sym] at he
  have h := congrArg (fun t => Polynomial.coeff t d) he.symm
  simp only [Polynomial.coeff_map] at h
  exact h

end FQHEResearch.ChargedB06.Radial
