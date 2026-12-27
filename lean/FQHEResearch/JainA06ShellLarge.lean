import FQHEResearch.JainA06ShellFamily

/-! §14. For a fixed finite list of positive multiplets, enforcing
uniqueness on all shells requires a term of at least six bodies. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA05Eigenspace JainA02ActualCurve

variable {p n : ℕ} {I : Type} {L : I → ShellTerm p}

theorem member_K (hp : 1 ≤ p) (z : Z n p) :
    (ZtoFlux n p z).val ∈ K (N n) p := by
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  rw [K_physical p g hg]
  apply ((original_Eq13 n p hp g hg).2 _).mp
  rw [(original_W_eq_Z n p hp).1]
  exact ((ZpairEquiv n p).symm z).prop

theorem another_mode (hp : 1 ≤ p) (n : ℕ) :
    ∃ z : Z n p, ¬ ∃ a : ℂ, z.val = a • physicalNative n p := by
  classical
  obtain ⟨hw,hd,_⟩ := original_W_eq_Z n p hp
  rw [hw,(ZpairEquiv n p).finrank_eq] at hd
  by_contra h
  push_neg at h
  let V := Submodule.span ℂ ({physicalNative n p} : Set (P (N n)))
  have hle : Z n p ≤ V := by
    intro f hf
    obtain ⟨a,ha⟩ := h ⟨f,hf⟩
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  have hs : Module.finrank ℂ V ≤ 1 := by
    simpa [V] using finrank_span_le_card (R:=ℂ) ({physicalNative n p} : Set (P (N n)))
  have hu := (Submodule.finrank_mono hle).trans hs
  rw [hd] at hu
  omega

theorem large_term_test (hp : 1 ≤ p) (h : UniqueShells L) (i : I)
    (hu : (L i).k ≤ 4) (hn : largeEnough p (L i).k (L i).m ≤ n+3) :
    KTest p ((L i).q (n+1)) := by
  let F := ZtoFlux n p ⟨physicalNative n p,native_mem n p hp⟩
  have hstat : Statistics p F.val := (native_mem n p hp).parity
  have hz := ((h (n+1) F hstat).mpr ⟨1,(one_smul ℂ F.val).symm⟩).2 i
  rw [← (L i).degree (n+1)] at hn
  have hq := large_reading hp (le_trans (by decide) (L i).order) hu
    ((L i).q (n+1)) hn (F:=F) rfl hz
  intro f hf hpeak
  rw [← reading_inner]
  exact hq _ hf ((weight_grade f).mp ((peak_flux_iff f).mp hpeak).2)

theorem high_term [Fintype I] (hp : 1 ≤ p) (h : UniqueShells L) :
    ∃ i, 5 ≤ (L i).k := by
  classical
  by_contra hex
  push_neg at hex
  let B := fun i => largeEnough p (L i).k (L i).m
  let n := Finset.univ.sup B
  obtain ⟨z,hz⟩ := another_mode hp n
  have hk := member_K hp z
  apply hz
  apply (h (n+1) (ZtoFlux n p z) hk.1).mp
  constructor
  · have hh := ((K_physical p (fun _ => 1) (fun _ _ _ => one_pos) _).mp hk).2
    exact ((levels_H0 p _ (fun _ _ _ => one_pos) _).mp hh) 1 (by decide) (by decide) (by decide)
  · intro i
    have ht : B i ≤ n := Finset.le_sup (f:=B) (Finset.mem_univ i)
    exact (large_term_test hp h i (by have := hex i; omega) (n:=n)
      (le_trans ht (by omega))).satisfies hk

end FQHEResearch.JainA06
