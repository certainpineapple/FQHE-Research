import FQHEResearch.JainDifferenceParity
import FQHEResearch.JainPrimePowersProduct
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Holomorphic pair motion in the plane. Move the particles to w−ξ and
w+ξ at their common center, leaving all spectator variables untouched. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial JainDifferencePrime
noncomputable section

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Pattern (n : ℕ) := Fin n → Bool
abbrev Wave (n : ℕ) := Pattern n → P n

variable {n : ℕ} (i j : Fin (n+1))

def half : P (n+1) := C (1/2 : ℂ)

theorem twice_half : (2 : P (n+1)) * half = 1 := by
  rw [half, ← map_ofNat (C : ℂ →+* P (n+1)) 2, ← map_mul]
  norm_num

def offset : P (n+1) := difference i j * half

def shift (k : Fin (n+1)) : Polynomial (P (n+1)) :=
  if k = i then Polynomial.C (X i + offset i j) - Polynomial.X
  else if k = j then Polynomial.C (X j - offset i j) + Polynomial.X
  else Polynomial.C (X k)

def displace : P (n+1) →+* Polynomial (P (n+1)) :=
  eval₂Hom (Polynomial.C.comp C) (shift i j)

theorem same_center : X i + offset i j = X j - offset i j := by
  have ht := congrArg (fun z => (X j - X i) * z) (twice_half (n := n))
  unfold offset difference
  linear_combination ht

theorem return_home (f : P (n+1)) : Polynomial.eval (offset i j) (displace i j f) = f := by
  have he : (Polynomial.evalRingHom (offset i j)).comp (displace i j) = RingHom.id _ := by
    apply ringHom_ext
    · intro r
      simp [displace, eval₂Hom_C]
    · intro k
      simp only [RingHom.comp_apply, displace, eval₂Hom_X', RingHom.id_apply,
        Polynomial.coe_evalRingHom, shift]
      split_ifs with hk hk <;> simp [hk]
  exact DFunLike.congr_fun he f

theorem displaced_difference (hne : i ≠ j) :
    displace i j (difference i j) = 2 * Polynomial.X := by
  simp only [displace, difference, map_sub, eval₂Hom_X', shift, if_pos rfl,
    if_true, if_neg hne.symm, same_center]
  ring

def Vanish (k : ℕ) (f : P (n+1)) :=
  ∀ r < k, (displace i j f).coeff r = 0

theorem vanish_iff (hne : i ≠ j) (k : ℕ) (f : P (n+1)) :
    Vanish i j k f ↔ difference i j ^ k ∣ f := by
  rw [Vanish, ← Polynomial.X_pow_dvd_iff]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨half ^ k * Polynomial.eval (offset i j) q, ?_⟩
    conv_lhs => rw [← return_home i j f, hq, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, offset, mul_pow]
    rw [mul_assoc]
    rfl
  · rintro ⟨q,hq⟩
    rw [hq, map_mul, map_pow, displaced_difference i j hne, mul_pow, mul_comm _ (Polynomial.X ^ k),
      mul_assoc]
    exact dvd_mul_right _ _

end
end FQHEResearch.StaticD03.Plane