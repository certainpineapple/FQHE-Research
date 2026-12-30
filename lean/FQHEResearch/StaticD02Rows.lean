import FQHEResearch.StaticD02Kernel
import FQHEResearch.ChargedB01PowerPhysicalFinal

/-! All tensor slots are transformed with the same two-component spinor rows. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial JainSphereChart

def transform (A : Label m → Label m → ℂ) (n : ℕ) :
    Exterior m n →ₗ[ℂ] Exterior m n where
  toFun T := ⟨chargedTensorTransform A n T.val, by
    intro r i j hij
    rw [← chargedTensorTransform_perm, ← chargedTensorTransform_neg]
    exact congrArg (fun U => chargedTensorTransform A n U r)
      (funext fun t => T.prop t i j hij)⟩
  map_add' T U := by
    apply Subtype.ext
    funext r
    change chargedTensorTransform A n (T.val + U.val) r =
      chargedTensorTransform A n T.val r + chargedTensorTransform A n U.val r
    simp only [chargedTensorTransform_explicit, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    apply Subtype.ext
    funext r
    change chargedTensorTransform A n (c • T.val) r =
      c * chargedTensorTransform A n T.val r
    simp only [chargedTensorTransform_explicit, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]

def rowMatrix (f g : Label m → ℂ[X]) (a b : Label m) : ℂ :=
  (if a.1 = 0 then f b else g b).coeff a.2.val

theorem transformed_wave (A : Label m → Label m → ℂ) (T : Exterior m n) (s : Sample n) :
    wave _ _ (transform A n T).val s =
      ∑ r, T.val r * ∏ i, ∑ a, A a (r i) * mode (s i) a := by
  classical
  rw [wave_apply]
  change (∑ r, chargedTensorTransform A n T.val r * ∏ i, mode (s i) (r i)) = _
  simp only [chargedTensorTransform_explicit, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  ring

theorem chart_hol (s : Axis × Axis) (r k : ℕ) :
    hol r k s.1.val (2 * Real.pi * s.2.val) = chartU s ^ r * chartV s ^ k := by
  rw [hol_eq_spinor_powers]
  have h₁ : hol 1 0 s.1.val (2 * Real.pi * s.2.val) = chartU s := by
    simp [hol, chartMode, radialAmp, JainSphereAngular.angularMode, chartU]
  have h₂ : hol 0 1 s.1.val (2 * Real.pi * s.2.val) = chartV s := by
    simp [hol, chartMode, radialAmp, JainSphereAngular.angularMode, chartV, mul_comm]
  rw [h₁,h₂]

theorem row_sum (f g : Label m → ℂ[X]) (s : Axis × Axis) (r : Label m) :
    ∑ a, rowMatrix f g a r * mode s a =
      chargedB01SpinorChart m (f r) (g r) s.1.val (2 * Real.pi * s.2.val) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [rowMatrix, mode, orbital, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide),
    chargedB01SpinorChart, chargedB01HomogeneousEval, Finset.mul_sum, chart_hol,
    pow_one, pow_zero, one_mul, mul_one]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end
end FQHEResearch.StaticD02
