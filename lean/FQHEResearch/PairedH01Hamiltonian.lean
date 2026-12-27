import FQHEResearch.PairedH01Projector

open scoped BigOperators
namespace FQHEResearch.PairedH01
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0

variable {n M : ℕ}

noncomputable def contactAt (p : ℕ) (t : Parameter) (S : Finset (Fin (n+1))) :
    H n M →ₗ[ℂ] H n M :=
  if h : S.card = 6 then penalty (frameFor S h) p M t else 0

/-- Spherical projector normalization. Every six-electron subset
contributes once, with independently positive low-body couplings. -/
noncomputable def hamiltonian (p : ℕ) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ) :
    H n M →ₗ[ℂ] H n M :=
  H0 p g + ∑ S : Finset (Fin (n+1)), (g6:ℂ) • contactAt (M:=M) p t S

theorem contact_expectation (p : ℕ) (t : Parameter) (S : Finset (Fin (n+1))) (x : H n M) :
    (@inner ℂ _ _ x (contactAt p t S x)).re = ‖contactAt p t S x‖^2 := by
  unfold contactAt
  split
  · exact penalty_expectation _ _ _ _
  · simp

theorem expectation (p : ℕ) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ) (x : H n M) :
    (@inner ℂ _ _ x (hamiltonian p t g g6 x)).re =
      (∑ S ∈ activeClusters n, g S.card * ‖lowProjector S (cutoff p S.card) x‖^2) +
      ∑ S : Finset (Fin (n+1)), g6 * ‖contactAt p t S x‖^2 := by
  unfold hamiltonian
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, inner_add_right,
    inner_sum, inner_smul_right, smul_eq_mul, Complex.add_re, H0_expectation, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    contact_expectation]

theorem hamiltonian_zero (p : ℕ) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) (x : H n M) :
    hamiltonian p t g g6 x = 0 ↔ H0 p g x = 0 ∧
      ∀ S : Finset (Fin (n+1)), contactAt p t S x = 0 := by
  have he (h : ∀ S : Finset (Fin (n+1)), contactAt p t S x = 0) :
      hamiltonian p t g g6 x = H0 p g x := by
    simp only [hamiltonian, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      h, smul_zero, Finset.sum_const_zero, add_zero]
  constructor
  · intro hx
    have hz := expectation p t g g6 x
    rw [hx, inner_zero_right, Complex.zero_re] at hz
    have h0 : 0 ≤ ∑ S ∈ activeClusters n, g S.card * ‖lowProjector S (cutoff p S.card) x‖^2 := by
      apply Finset.sum_nonneg
      intro S hS
      have hs : 2 ≤ S.card ∧ S.card ≤ 5 := (Finset.mem_filter.mp hS).2
      exact mul_nonneg (hg _ hs.1 hs.2).le (sq_nonneg _)
    have h6 (S : Finset (Fin (n+1))) : contactAt p t S x = 0 := by
      have hn (T : Finset (Fin (n+1))) : 0 ≤ g6 * ‖contactAt p t T x‖^2 :=
        mul_nonneg hg6.le (sq_nonneg _)
      have hl := Finset.single_le_sum (fun T (_ : T ∈ Finset.univ) => hn T) (Finset.mem_univ S)
      have hs : g6 * ‖contactAt p t S x‖^2 = 0 := le_antisymm (by linarith) (hn S)
      exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hs).resolve_left hg6.ne'))
    exact ⟨(he h6).symm.trans hx, h6⟩
  · rintro ⟨h0,h6⟩
    exact (he h6).trans h0

end FQHEResearch.PairedH01
