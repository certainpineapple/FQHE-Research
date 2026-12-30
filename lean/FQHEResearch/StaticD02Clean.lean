import FQHEResearch.StaticD02Simple

/-! Noncoincident spectator configurations in the affine chart. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def collapse (e : Pair n) := chargedCollapse e.val.1 e.val.2

def rest (e : Pair n) : Poly n :=
  ∏ f ∈ (pairs n).erase e.val,
    MvPolynomial.rename (collapse e) (chargedDifference f.1 f.2)

theorem rest_ne (e : Pair n) : rest e ≠ 0 := by
  letI : NoZeroDivisors (Poly n) := finiteMvPolynomial_noZeroDivisors ℂ n
  apply Finset.prod_ne_zero_iff.mpr
  intro f hf
  have hf' := Finset.mem_erase.mp hf
  exact chargedDifference_other_rename_ne_zero _ _ e.prop
    (Finset.mem_filter.mp hf'.2).2 hf'.1

def Chart (s : Sample n) (z : Fin n → ℂ) : Prop :=
  ∀ i, uAt s i ≠ 0 ∧ vAt s i = uAt s i * z i

theorem chart_exists (z : Fin n → ℂ) : ∃ s : Sample n, Chart s z := by
  choose f hf using fun i => chart_cover (z i)
  exact ⟨f,hf⟩

theorem unit_at (s : Sample n) (i : Fin n) :
    uAt s i * star (uAt s i) + vAt s i * star (vAt s i) = 1 :=
  DFunLike.congr_fun (spinor_unit i) s

theorem hu_zero (e : Pair n) (s : Sample n) (M : ℕ) (i : Fin n) :
    (hu e s M i).coeff 0 = uAt s (collapse e i) :=
  congrFun (frame_zero e (scale M) (uAt s) (fun j => -star (vAt s j))) i

theorem hv_zero (e : Pair n) (s : Sample n) (M : ℕ) (i : Fin n) :
    (hv e s M i).coeff 0 = vAt s (collapse e i) :=
  congrFun (frame_zero e (scale M) (vAt s) (fun j => star (uAt s j))) i

theorem collapse_eq (e : Pair n) : collapse e e.val.1 = collapse e e.val.2 := by
  simp [collapse, chargedCollapse]

theorem delta_at_zero (e : Pair (q+1)) (s : Sample (q+1)) (M : ℕ) :
    (delta (hu e s M) (hv e s M)).coeff 0 = 0 := by
  apply delta_zero _ _ e
  · rw [hu_zero, hu_zero, collapse_eq]
  · rw [hv_zero, hv_zero, collapse_eq]

theorem bracket_linear (e : Pair n) (s : Sample n) (M : ℕ) :
    (bracket (hu e s M) (hv e s M) e.val).coeff 1 = 2 * scale M := by
  have h := e.prop.ne'
  simp only [bracket, hu, hv, frame, if_true, if_neg h, coeff_sub, coeff_add,
    mul_coeff_one, coeff_C_zero, coeff_C_succ, coeff_C_mul_X, coeff_X_one, if_false, zero_ne_one]
  calc
    _ = 2 * scale M * (uAt s e.val.1 * star (uAt s e.val.1) +
        vAt s e.val.1 * star (vAt s e.val.1)) := by ring
    _ = _ := by rw [unit_at, mul_one]

theorem delta_at_one {e : Pair (q+1)} {s : Sample (q+1)} {M : ℕ}
    (hM : 0 < M) {z : Fin (q+1) → ℂ} (hs : Chart s z)
    (hr : MvPolynomial.eval z (rest e) ≠ 0) :
    (delta (hu e s M) (hv e s M)).coeff 1 ≠ 0 := by
  apply delta_simple _ _ e _ (delta_at_zero e s M)
  · rw [bracket, coeff_sub, mul_coeff_zero, mul_coeff_zero, hu_zero, hu_zero,
      hv_zero, hv_zero, collapse_eq, sub_self]
  · rw [bracket_linear]
    exact mul_ne_zero (by norm_num) (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'))
  · intro f hf hne
    rw [rest, map_prod] at hr
    have hn := Finset.prod_ne_zero_iff.mp hr f (Finset.mem_erase.mpr ⟨hne,hf⟩)
    rw [MvPolynomial.eval_rename, chargedDifference, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_X] at hn
    rw [bracket, coeff_sub, mul_coeff_zero, mul_coeff_zero, hu_zero, hu_zero,
      hv_zero, hv_zero, (hs _).2, (hs _).2]
    convert mul_ne_zero (mul_ne_zero (hs (collapse e f.1)).1 (hs (collapse e f.2)).1) hn using 1
    simp only [Function.comp_apply]
    ring
  · intro i
    rw [hu_zero]
    exact (hs _).1

end
end FQHEResearch.StaticD02
