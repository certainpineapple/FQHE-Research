import FQHEResearch.PairedH04Penalty

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02GlobalRaise

variable {n M p : ℕ} {ι : Type} (F : ι → Module.Dual ℂ (P n))
    (t : Parameter) (g : ℕ → ℝ) (g6 μ : ℝ)

noncomputable def selectedKernel (p M : ℕ) : Submodule ℂ (H n M) :=
  (⨅ σ : Equiv.Perm (Fin (n+1)), LinearMap.ker
    (permH σ - (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • LinearMap.id)) ⊓
    LinearMap.ker (hamiltonian (n:=n) (M:=M) p t g g6 + (μ:ℂ) • contact F M)

variable (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) (hμ : 0 < μ)

include hg hg6 hμ

theorem sum_zero (x : H n M) :
    (hamiltonian (n:=n) (M:=M) p t g g6 + (μ:ℂ) • contact F M) x = 0 ↔
      hamiltonian p t g g6 x = 0 ∧ contact F M x = 0 := by
  rw [LinearMap.add_apply,LinearMap.smul_apply]
  constructor
  · intro h
    have he := congrArg (fun y : H n M => (@inner ℂ _ _ x y).re) h
    simp only [inner_add_right,inner_smul_right,inner_zero_right,Complex.add_re,
      Complex.zero_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      expectation,contact_expectation] at he
    have h0 : 0 ≤ ∑ S ∈ activeClusters n, g S.card * ‖lowProjector S (cutoff p S.card) x‖^2 := by
      apply Finset.sum_nonneg
      intro S hS
      have hs : 2 ≤ S.card ∧ S.card ≤ 5 := (Finset.mem_filter.mp hS).2
      exact mul_nonneg (hg _ hs.1 hs.2).le (sq_nonneg _)
    have h6 : 0 ≤ ∑ S : Finset (Fin (n+1)), g6 * ‖contactAt p t S x‖^2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg hg6.le (sq_nonneg _)
    have hz : contact F M x = 0 := by
      rw [contact_zero]
      intro σ
      have hl := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun τ => ‖penaltyAt F M τ x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
      have ht : μ * ‖penaltyAt F M σ x‖^2 ≤ 0 :=
        le_trans (mul_le_mul_of_nonneg_left hl hμ.le) (by linarith)
      have hu := nonpos_of_mul_nonpos_right ht hμ
      exact (penaltyAt_zero _ _ _ _).mp (norm_eq_zero.mp
        (pow_eq_zero (le_antisymm hu (sq_nonneg _))))
    exact ⟨by simpa [hz] using h,hz⟩
  · rintro ⟨hh,hc⟩
    rw [hh,hc,smul_zero,add_zero]

omit hg hg6 hμ in
theorem w_contact {k : ℕ} (hp : 0 < p) {ι : Type}
    (R : ι → Module.Dual ℂ (P (N k))) (w : W k p) :
    contact R (flux k p) (physical k p hp w) = 0 ↔
      ∀ i, R i (particleComplexEquiv (k+2) w.val) = 0 := by
  let f := toFlux k p hp w
  have hf : f.val ∈ Z k p := W_le_Zpair k p hp w.prop
  have hg' : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (fun _ : ℕ => (1:ℝ)) j :=
    fun _ _ _ => one_pos
  obtain ⟨hpar,h0⟩ := (physical_kernel_iff_Z k p _ hg' f).mp hf
  have hr := (JainA02OriginalSinglet.original_zero_modes_singlet k p hp _ hg' f hpar h0).1
  have hr' : globalRaise f.val = 0 := congrArg Subtype.val hr
  exact contact_iff R _ f hr' hpar

end FQHEResearch.PairedH04
