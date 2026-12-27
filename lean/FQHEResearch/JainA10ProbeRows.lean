import Mathlib.Tactic.LinearCombination
import FQHEResearch.JainA05DetectorChain
import FQHEResearch.JainA05RankStabilityFamily

namespace FQHEResearch.JainA10Probe
open Polynomial JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalRows JainA05RowSweep JainA05RowProducts

/-! (A.4)–(A.5). With Q=∏(X−wᵢ), the polynomial SB is Q^(p+1)Q'.
The input row stores the multiplier of ∂ directly, i.e. its second
component equals b/p in the convention of the paper. -/

variable {q p : ℕ}

noncomputable def Q (w : Fin (q+1) → ℂ) : ℂ[X] := ∏ i, (X - C (w i))

noncomputable def remainder (p : ℕ) (w : Fin (q+1) → ℂ) (i : Fin (q+1)) : ℂ[X] :=
  ∏ j ∈ Finset.univ.erase i, factor (w j) (p+1)

noncomputable def active (p : ℕ) (w : Fin (q+1) → ℂ) (r : Row) : Row :=
  ((Q w)^(p+2)*r.1 - C ((2*p:ℕ):ℂ) * (Q w)^(p+1) * derivative (Q w) * r.2,
   (Q w)^(p+2)*r.2)

noncomputable def probeRows (p : ℕ) (w : Fin (q+1) → ℂ) (R : Fin (q+1) → Row) :
    Fin (ambient q + 1) → Row :=
  pairs p (active p w ∘ R) (q+1) w (remainder p w)

/-- Literal 3k-row determinant used for detection, including p=1. -/
noncomputable def probe (p : ℕ) (w : Fin (q+1) → ℂ) (R : Fin (q+1) → Row) : P (ambient q) :=
  localDet p (probeRows p w R)

theorem probe_mem (p : ℕ) (w : Fin (q+1) → ℂ) (R : Fin (q+1) → Row) :
    probe p w R ∈ U (ambient q) p := localDet_mem _ _

theorem remainder_high (p : ℕ) (w : Fin (q+1) → ℂ) (i j : Fin (q+1)) (h : i ≠ j) :
    factor (w i) (p+1) ∣ remainder p w j := by
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

theorem remainder_ne (p : ℕ) (w : Fin (q+1) → ℂ) (hw : Function.Injective w)
    (i : Fin (q+1)) : (remainder p w i).eval (w i) ≠ 0 := by
  rw [remainder,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  simp only [factor,eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hw.ne (Finset.mem_erase.mp hj).1.symm))

theorem active_high (p : ℕ) (w : Fin (q+1) → ℂ) (i : Fin (q+1)) (r : Row) :
    High p (w i) (active p w r) := by
  have hd : X-C (w i) ∣ Q w := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd₁ : factor (w i) (p+1) ∣ Q w ^ (p+1) := pow_dvd_pow_of_dvd hd _
  have hd₂ : factor (w i) (p+1) ∣ Q w ^ (p+2) := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_left hd₁ _
  exact ⟨dvd_sub (dvd_mul_of_dvd_left hd₂ _) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd₁ _) _) _), dvd_mul_of_dvd_left hd₂ _⟩

theorem G_eq (p : ℕ) (w : Fin (q+1) → ℂ) : G p w = Q w ^ (2*p) := by
  simp only [G,Q,factor,Finset.prod_pow]

theorem corrected (hp : 1 ≤ p) (w : Fin (q+1) → ℂ) (r : Row) :
    JainA05RowProducts.rightMul (G p w) (active p w r) = JainA05RowProducts.leftMul (Q w ^ (3*p+2)) r := by
  have he : 3*p+2 = (p+2)+2*p := by omega
  have hG : Q w^(p+2) * derivative (Q w ^ (2*p)) =
      C ((2*p:ℕ):ℂ) * Q w^(p+1) * derivative (Q w) * Q w^(2*p) := by
    have hd : Q w^(2*p) = Q w^(2*p-1) * Q w := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*p)]
    rw [derivative_pow,hd,pow_succ (Q w) (p+1)]
    ring
  rw [G_eq,he,pow_add]
  apply Prod.ext
  · simp only [JainA05RowProducts.rightMul,JainA05RowProducts.leftMul,active]
    linear_combination r.2 * hG
  · simp only [JainA05RowProducts.rightMul,JainA05RowProducts.leftMul,active]
    ring

end FQHEResearch.JainA10Probe
