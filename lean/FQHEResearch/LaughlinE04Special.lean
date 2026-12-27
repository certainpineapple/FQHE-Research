import FQHEResearch.LaughlinE04Substitute
import FQHEResearch.LaughlinE04Tilt

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries
variable {a b r t : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]

omit [Algebra ℝ R] in
lemma cap_elementary (x : Fin b → R) : Capped (elementary x) b := by
  simpa [elementary] using capped_prod univ (fun i => forward (x i))
    (fun _ => 1) (fun i _ => capped_forward _)

/-- Substitute the whole series of elementary symmetric functions. -/
theorem substitute_series {H : PowerSeries R} (hH : Capped H b)
    (h0 : constantCoeff R H = 1) :
    ∃ T : P b →ₗ[ℝ] R, Substitutes T ∧ ∀ j,
      T (coeff (P b) j (elementary MvPolynomial.X)) = coeff R j H := by
  obtain ⟨T,hT,hz⟩ := substitution_exists
    (fun i : Fin b => (-1) ^ (i.val+1) * coeff R (i.val+1) H)
  refine ⟨T,hT,fun j => ?_⟩
  by_cases hj : b < j
  · rw [hH _ hj, cap_elementary _ _ hj, map_zero]
  cases j with
  | zero =>
    rw [elementary_coeff, pow_zero, one_mul, elem, MvPolynomial.esymm_zero, hT.unit,
        coeff_zero_eq_constantCoeff_apply, h0]
  | succ j =>
    let i : Fin b := ⟨j, by omega⟩
    rw [elementary_coeff]
    change T ((-1)^(i.val+1) * elem b (i.val+1)) = _
    have he : (-1 : P b) ^ (i.val+1) * elem b (i.val+1) =
        ((-1 : ℝ) ^ (i.val+1)) • elem b (i.val+1) := by simp [Algebra.smul_def]
    rw [he, map_smul, hz, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc,
        ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- The substitution E_B(t) ↦ E_A(t)^(-s) multiplies each power sum by −s. -/
theorem substitute_powers (x : Fin a → R) (h : Capped (complete x t) b) :
    ∃ T : P b →ₗ[ℝ] R, Substitutes T ∧ ∀ w,
      T (ps b w) = (-(t : ℝ)) ^ w.length • pw x w := by
  obtain ⟨T,hT,hc⟩ := substitute_series h (flow_complete x t).1
  have he : (fun k => T (powers MvPolynomial.X k)) = (fun k => (-(t:ℝ)) • powers x k) := by
    apply moment_unique (-1) (by simp)
    intro d
    have hh := hc d
    rw [elementary_coeff, elem_expansion, map_moment, complete_expansion] at hh
    rw [moment_word_scale, neg_mul_neg, one_mul]
    refine Eq.trans ?_ hh
    exact moment_congr _ _ fun w _ => (hT.map_ps w).symm
  refine ⟨T,hT,fun w => ?_⟩
  rw [hT.map_ps, he]
  exact word_scale _ _ _

lemma substitute_g (x : Fin a → R) (T : P b →ₗ[ℝ] R)
    (h : ∀ w, T (ps b w) = (-(t:ℝ)) ^ w.length • pw x w) (r j : ℕ) :
    T (g b r j) = coeff R j (elementary x ^ (r*t)) := by
  rw [g, complete_expansion, map_moment, elementary_expansion, Nat.cast_mul, ← mul_neg,
    ← moment_scale _ (-(t : ℝ))]
  exact moment_congr _ _ fun w _ => h w

end FQHEResearch.LaughlinE04
