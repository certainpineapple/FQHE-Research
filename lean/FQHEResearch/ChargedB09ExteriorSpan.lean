import FQHEResearch.ChargedB09ExteriorSynthesis
import FQHEResearch.ChargedB09ShellSpan

namespace FQHEResearch.ChargedB09
open MvPolynomial

/-- Full finite-sector synthesis range, not a statement merely about
a selected highest-weight subspace. -/
theorem exteriorSynthesis_range (k h : ℕ) :
    LinearMap.range (exteriorSynthesis k h) = Submodule.span ℂ
      (Set.range (fun S : ExteriorRows k h => exteriorSlater S)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ S : ExteriorRows k h, (x S / sqrtGauge S) • exteriorSlater S) ∈ _
    apply Submodule.sum_mem
    intro S _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨S,rfl⟩
    refine ⟨EuclideanSpace.single S (sqrtGauge S),?_⟩
    change (∑ T : ExteriorRows k h, (EuclideanSpace.single S (sqrtGauge S) T /
      sqrtGauge T) • exteriorSlater T) = _
    rw [Finset.sum_eq_single S]
    · simp [EuclideanSpace.single_apply,sqrtGauge_ne]
    · intro T _ hn
      simp [EuclideanSpace.single_apply,hn,Ne.symm hn]
    · simp

/-- Arbitrary reordering of the real orbital determinant changes it
only by the actual permutation sign. -/
theorem physicalSlater_row_perm (W : Fin 8 → Operator) (σ : Equiv.Perm (Fin 8)) :
    Promotion.slater (q:=7) (m:=3) 2 (W ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ):ℂ) • Promotion.slater (q:=7) (m:=3) 2 W := by
  let c : ℂ := ((Equiv.Perm.sign σ : ℤ):ℂ)
  have hm (π : chargedPowerCopies 2 8) (e : Fin 8 → Fin 18) :
      Promotion.matrix (p:=2) (q:=7) (m:=3) (W ∘ σ) π e =
        (Promotion.matrix (p:=2) (q:=7) (m:=3) W π e).submatrix σ id := by
    ext i j
    rfl
  have hd (π : chargedPowerCopies 2 8) (e : Fin 8 → Fin 18) :
      (Promotion.matrix (p:=2) (q:=7) (m:=3) (W ∘ σ) π e).det =
        c * (Promotion.matrix (p:=2) (q:=7) (m:=3) W π e).det := by
    rw [hm,Matrix.det_permute]
  unfold Promotion.slater
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [hd,MvPolynomial.smul_monomial,smul_eq_mul,Finset.mul_sum]
  apply congrArg (MvPolynomial.monomial (chargedExponentVector fun i => (e i).val))
  apply Finset.sum_congr rfl
  intro π _
  ring

end FQHEResearch.ChargedB09
