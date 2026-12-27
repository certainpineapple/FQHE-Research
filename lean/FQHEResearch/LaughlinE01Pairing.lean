import FQHEResearch.LaughlinE01Log
import Mathlib.Tactic.LinearCombination

/-! The top-coefficient pairing and the reflection term in its adjoint. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s : ℕ} {i j : Fin s} {r : ℕ}

local instance : NoZeroDivisors (P s) := finiteMvPolynomial_noZeroDivisors ℂ s

def top (L : ℕ) : P s →ₗ[ℂ] ℂ := lcoeff ℂ (idx (fun _ => L))

theorem top_rename (L : ℕ) (σ : Perm (Fin s)) (p : P s) :
    top L (rename σ p) = top L p :=
  read_rename σ (fun _ => L) p

theorem top_euler (L : ℕ) (i : Fin s) (p : P s) :
    top L (euler i p) = (L : ℂ) * top L p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [euler, X_mul_pderiv_monomial, map_nsmul, nsmul_eq_mul]
    simp only [top, lcoeff_apply]
    rw [coeff_monomial]
    split
    · next h => rw [h]; rfl
    · simp
  | add f g hf hg => rw [euler, map_add, mul_add, map_add, map_add, mul_add, ← hf, ← hg]; rfl

def reduced (r : ℕ) (i j : Fin s) := Δ s ^ (2*r-1) * omitted i j

theorem reduced_eq (hr : 0 < r) (h : i ≠ j) :
    (X i - X j) * reduced r i j = Δ s ^ (2*r) := by
  rw [reduced, mul_left_comm, omitted_eq h, ← pow_succ, Nat.sub_add_cancel (by omega)]

theorem reduced_swap (hr : 0 < r) (h : i ≠ j) :
    rename (swap i j) (reduced r i j) = -reduced r i j := by
  apply mul_left_cancel₀ (pair_ne h.symm)
  have e := congrArg (rename (swap i j) : P s →ₐ[ℂ] P s) (reduced_eq hr h)
  rw [map_mul, map_sub, rename_X, rename_X, swap_apply_left, swap_apply_right,
    rename_even] at e
  rw [e, ← neg_sub (X i : P s) (X j), neg_mul_neg, reduced_eq hr h]

def pairing (r L : ℕ) : P s →ₗ[ℂ] P s →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => top L (Δ s ^ (2*r) * f * g))
    (by intros; simp [mul_add, add_mul]) (by intros; simp [mul_smul_comm, smul_mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_smul_comm])

theorem pairing_apply (r L : ℕ) (f g : P s) :
    pairing r L f g = top L (Δ s ^ (2*r) * f * g) := rfl

theorem pairing_comm (r L : ℕ) (f g : P s) :
    pairing r L f g = pairing r L g f := by
  rw [pairing_apply, pairing_apply, mul_right_comm]

theorem pair_adjoint (hr : 0 < r) (L : ℕ) (h : i ≠ j) (f g : P s) :
    pairing r L (exchange i j f) g + pairing r L f (g - exchange j i g) =
      top L (2 * X i * reduced r i j * f * g) := by
  let D := reduced r i j
  let τ := rename (swap i j) (R := ℂ)
  have ht : top L (X i * D * τ f * g) = -top L (X j * D * f * τ g) := by
    rw [← top_rename L (swap i j)]
    have hid : rename (swap i j) (τ f) = f := by
      dsimp [τ]
      rw [rename_rename, show swap i j ∘ swap i j = id by funext k; simp, rename_id_apply]
    rw [map_mul (rename (swap i j)), map_mul (rename (swap i j)),
      map_mul (rename (swap i j)), rename_X, swap_apply_left, reduced_swap hr h, hid,
      mul_neg, neg_mul, neg_mul, map_neg]
  have he : (X i - X j) * exchange j i g = -(X j * (g - τ g)) := by
    rw [← neg_sub (X j : P s) (X i), neg_mul, exchange_eq, swap_comm j i]
  have e : Δ s ^ (2*r) * exchange i j f * g + Δ s ^ (2*r) * f * (g - exchange j i g) =
      2 * X i * D * f * g - (X i * D * τ f * g + X j * D * f * τ g) := by
    rw [← reduced_eq hr h]
    change (X i - X j) * D * _ * _ + (X i - X j) * D * _ * _ = _
    have ha : (X i - X j) * exchange i j f = X i * (f - τ f) := exchange_eq i j f
    linear_combination D*g*ha - D*f*he
  rw [pairing_apply, pairing_apply, ← map_add, e, map_sub, map_add, ht,
    neg_add_cancel, sub_zero]

end FQHEResearch.Laughlin
