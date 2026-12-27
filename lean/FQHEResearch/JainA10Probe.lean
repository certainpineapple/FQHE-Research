import FQHEResearch.JainA10ProbeRead
import FQHEResearch.JainA10ProbeWindow

namespace FQHEResearch.JainA10Probe
open Polynomial JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalRows JainA05RowSweep JainA05RowProducts

variable {q p M T : ℕ}

/-- One 3k-particle input independent of the operator being tested.
It preserves the exact bound (A.2) for arbitrary homogeneous v∈U_k,
including a linear combination of determinants. -/
def Represents (p T : ℕ) (w : Fin (q+1) → ℂ) (v : P q) : Prop :=
  ∃ F : P (ambient q), F ∈ U (ambient q) p ∧ F.totalDegree ≤ window q p T ∧
    ∀ (h : P q →ₗ[ℂ] P q) (A : P (ambient q) →ₗ[ℂ] P (ambient q)),
      ActsOn (split q) h A → detector p w (A F) =
        scalar p w * MvPolynomial.eval w (h (v * multiplier p w))

theorem represents_zero (p T : ℕ) (w : Fin (q+1) → ℂ) : Represents p T w 0 := by
  refine ⟨0,Submodule.zero_mem _,by simp,?_⟩
  intros
  simp

theorem represents (hp : 1 ≤ p) (w : Fin (q+1) → ℂ) {v : P q}
    (hv : v ∈ Ugrade q p M) (ht : M ≤ T) : Represents p T w v := by
  rw [Ugrade_ordinary hp] at hv
  induction hv using Submodule.span_induction with
  | zero => exact represents_zero _ _ _
  | add f g _ _ hf hg =>
    obtain ⟨F,hF,hF',h₁⟩ := hf
    obtain ⟨G,hG,hG',h₂⟩ := hg
    refine ⟨F+G,Submodule.add_mem _ hF hG,
      (MvPolynomial.totalDegree_add _ _).trans (max_le hF' hG'),?_⟩
    intro h A ha
    rw [map_add,map_add,h₁ h A ha,h₂ h A ha,add_mul,map_add,map_add,mul_add]
  | smul c f _ hf =>
    obtain ⟨F,hF,hF',h₁⟩ := hf
    refine ⟨c • F,Submodule.smul_mem _ c hF,
      (MvPolynomial.totalDegree_smul_le _ _).trans hF',?_⟩
    intro h A ha
    rw [map_smul,map_smul,h₁ h A ha,smul_mul_assoc,map_smul,smul_eq_mul,Algebra.smul_def,
      MvPolynomial.algebraMap_eq,map_mul (MvPolynomial.eval w),MvPolynomial.eval_C,mul_left_comm]
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    dsimp only
    by_cases hn : MvPolynomial.homogeneousComponent M (localDet p (ordinary ∘ b)) = 0
    · rw [hn]
      exact represents_zero _ _ _
    let d := ordinaryWeight ∘ b
    have hb : ∀ i, RowGrade ((ordinary ∘ b) i) (d i) := fun i => ordinary_grade _
    have hd := localDet_grade p M _ d hb hn
    rw [localDet_component_eq p M _ d hb hn]
    refine ⟨probe p w (ordinary ∘ b),probe_mem _ _ _,
      probe_bound hp w _ d (fun i => grade_bound (hb i)) (by omega),?_⟩
    intro h A ha
    rw [read hp w _ h A ha,mul_comm _ (multiplier p w)]

/-- Equation (A.7) from the detector hypothesis on the finite window.
The detector is exchange-signed, but the operator need not preserve
the full 3k-body exchange character. -/
theorem detect (hp : 1 ≤ p) (w : Fin (q+1) → ℂ) (hw : Function.Injective w)
    (h : P q →ₗ[ℂ] P q) (A : P (ambient q) →ₗ[ℂ] P (ambient q))
    (ha : ActsOn (split q) h A) {v : P q}
    (hv : v ∈ Ugrade q p M) (ht : M ≤ T)
    (hzero : ∀ F ∈ U (ambient q) p, MvPolynomial.totalDegree F ≤ window q p T →
      detector p w (A F) = 0) :
    MvPolynomial.eval w (h (v * multiplier p w)) = 0 := by
  obtain ⟨F,hF,hd,he⟩ := represents hp w hv ht
  exact (mul_eq_zero.mp ((he h A ha).symm.trans (hzero F hF hd))).resolve_left
    (scalar_ne p w hw)

end FQHEResearch.JainA10Probe
