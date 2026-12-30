import FQHEResearch.StaticD02Delta

/-! A single coincidence is a simple root provided no other pair meets. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

theorem delta_zero (a b : Fin (q+1) → ℂ[X]) (e : Pair (q+1))
    (ha : (a e.val.1).coeff 0 = (a e.val.2).coeff 0)
    (hb : (b e.val.1).coeff 0 = (b e.val.2).coeff 0) :
    (delta a b).coeff 0 = 0 := by
  have hc (k : ℂ) : constantCoeff (algebraMap ℂ ℂ[X] k) = algebraMap ℂ ℂ k := by simp
  change constantCoeff (delta a b) = 0
  rw [map_delta _ hc]
  have hs := delta_swap e.prop.ne (constantCoeff ∘ a) (constantCoeff ∘ b)
  have hm (f : Fin (q+1) → ℂ[X])
      (hf : (f e.val.1).coeff 0 = (f e.val.2).coeff 0) :
      (constantCoeff ∘ f) ∘ Equiv.swap e.val.1 e.val.2 = constantCoeff ∘ f := by
    funext i
    by_cases hi : i = e.val.1
    · subst i; simp [hf]
    by_cases hj : i = e.val.2
    · subst i; simp [hf]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hm a ha, hm b hb] at hs
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul, mul_zero]
  exact eq_neg_iff_add_eq_zero.mp hs

theorem delta_simple (a b : Fin (q+1) → ℂ[X]) (e : Pair (q+1))
    (ha : ∀ i, (a i).coeff 0 ≠ 0)
    (hδ : (delta a b).coeff 0 = 0)
    (h₀ : (bracket a b e.val).coeff 0 = 0)
    (h₁ : (bracket a b e.val).coeff 1 ≠ 0)
    (hrest : ∀ f ∈ pairs (q+1), f ≠ e.val → (bracket a b f).coeff 0 ≠ 0) :
    (delta a b).coeff 1 ≠ 0 := by
  have H (i) : a i ≠ 0 := fun h => ha i (by rw [h, coeff_zero])
  have he : e.val ∈ pairs (q+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.prop⟩
  have hx : (∏ i, (a i) ^ q).coeff 0 ≠ 0 := by
    change constantCoeff (∏ i, (a i) ^ q) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ (ha i)
  let g := ∏ f ∈ (pairs (q+1)).erase e.val, bracket a b f
  have hg : g.coeff 0 ≠ 0 := by
    change constantCoeff (∏ f ∈ (pairs (q+1)).erase e.val, bracket a b f) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun f hf =>
      hrest f (Finset.mem_erase.mp hf).2 (Finset.mem_erase.mp hf).1
  intro h
  have hid := delta_poly a b H
  rw [← Finset.mul_prod_erase _ (bracket a b) he] at hid
  have hz := congrArg (fun f : ℂ[X] => f.coeff 1) hid
  dsimp only at hz
  simp only [mul_coeff_one, mul_coeff_zero, h, hδ, h₀, zero_mul, mul_zero,
    zero_add, add_zero] at hz
  exact mul_ne_zero hx (mul_ne_zero h₁ hg) hz.symm

end
end FQHEResearch.StaticD02
