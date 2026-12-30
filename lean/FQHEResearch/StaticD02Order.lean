import FQHEResearch.StaticD02Frame

/-! Truncated two-variable contact ideals and a simple holomorphic factor. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def Vanish (p : ℕ) (P : Series ℂ) : Prop :=
  ∀ a b : ℕ, a + b < p → (P.coeff a).coeff b = 0

theorem product_coeff (g : ℂ[X]) (P : Series ℂ) (a b : ℕ) :
    ((ξ g * P).coeff a).coeff b =
      ∑ r ∈ Finset.antidiagonal a, g.coeff r.1 * (P.coeff r.2).coeff b := by
  rw [coeff_mul, finset_sum_coeff]
  simp only [ξ, coe_mapRingHom, coeff_map, coeff_C_mul]

theorem Vanish.mul {g : ℂ[X]} {P : Series ℂ} (h : Vanish p P) (h₀ : g.coeff 0 = 0) :
    Vanish (p+1) (ξ g * P) := by
  intro a b hab
  rw [product_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i + j = a := Finset.mem_antidiagonal.mp hij
  by_cases hi : i = 0
  · simp [hi, h₀]
  · change g.coeff i * (P.coeff j).coeff b = 0
    rw [h j b (by omega), mul_zero]

theorem Vanish.cancel {g : ℂ[X]} {P : Series ℂ} (h : Vanish (p+1) (ξ g * P))
    (h₀ : g.coeff 0 = 0) (h₁ : g.coeff 1 ≠ 0) : Vanish p P := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    have he := h (a+1) b (by omega)
    rw [product_coeff, Finset.sum_eq_single (1,a)] at he
    · exact (mul_eq_zero.mp he).resolve_left h₁
    · rintro ⟨i,j⟩ hij hne
      have hs : i + j = a+1 := Finset.mem_antidiagonal.mp hij
      change g.coeff i * (P.coeff j).coeff b = 0
      by_cases hi : i = 0
      · rw [hi, h₀, zero_mul]
      · have hj : j < a := by
          by_contra! hn
          exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
        rw [ih j hj b (by omega), mul_zero]
    · simp [Finset.mem_antidiagonal, Nat.add_comm]

theorem pairAt_order_iff (T : Table n m) :
    (∀ e s, Vanish p (pairAt m e s T)) ↔
    ∀ (e : Pair n) (a b : ℕ), a + b < p → pairCoeff m e a b T = 0 := by
  constructor
  · intro h e a b hab
    ext s
    exact (pairAt_coeff e s T a b).symm.trans (h e s a b hab)
  · intro h e s a b hab
    rw [pairAt_coeff, h e a b hab]
    rfl

end
end FQHEResearch.StaticD02
