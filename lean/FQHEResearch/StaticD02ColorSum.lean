import FQHEResearch.StaticD02Clean

/-! Splitting off the individual antiholomorphic slots at fixed holomorphic coordinates. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def chooseColor {R : Type*} (a b : Fin n → R) (β : Color n) (i : Fin n) : R :=
  if β i = 0 then a i else b i

def colors (r : Fin n → Label m) : Color n := fun i => (r i).1

theorem component_sum (T : Table n m) (β : Color n) (z : Fin n → ℂ) :
    MvPolynomial.eval z (component T β) =
      ∑ r, if colors r = β then T r * ∏ i, z i ^ (r i).2.val else 0 := by
  classical
  simp only [component, chargedComponentMvPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finsupp.prod_fintype]
  · have he : (∀ i, (r i).1 = β i) ↔ colors r = β := funext_iff.symm
    have he' (i : Fin n) :
        (Finsupp.equivFunOnFinite.symm (fun j : Fin n => (r j).2.val)) i = (r i).2.val :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin n => (r j).2.val)) i
    simp only [he, ite_mul, zero_mul, he']
  · simp

theorem color_sum (T : Table n m) (a z : Fin n → ℂ) (b c : Fin n → ℂ[X]) :
    expand m (C ∘ a) (C ∘ (fun i => a i * z i)) b c T =
      C (∏ i, a i ^ (m+1)) *
        ∑ β : Color n, C (MvPolynomial.eval z (component T β)) *
          ∏ i, chooseColor b c β i := by
  classical
  change (∑ r, T r • ∏ i, orbital (C (a i)) (C (a i * z i)) (b i) (c i) (r i)) = _
  simp only [component_sum, map_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (colors r)]
  · simp only [if_true, map_mul, map_prod, map_pow, Algebra.smul_def, algebraMap_eq]
    have he (i : Fin n) :
        orbital (C (a i)) (C (a i) * C (z i)) (b i) (c i) (r i) =
          C (a i) ^ (m+1) * C (z i) ^ (r i).2.val * chooseColor b c (colors r) i := by
      rw [orbital, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      rfl
    simp_rw [he, Finset.prod_mul_distrib]
    ring
  · intro β _ hβ
    simp [hβ.symm]
  · simp

theorem pair_constant (T : Table n m) (e : Pair n) (M : ℕ) {s : Sample n}
    {z : Fin n → ℂ} (hs : Chart s z) :
    (pairAt M e s T).coeff 0 =
      C (∏ i, uAt s (collapse e i) ^ (m+1)) *
        ∑ β : Color n, C (MvPolynomial.eval (z ∘ collapse e) (component T β)) *
          ∏ i, chooseColor (au e s M) (av e s M) β i := by
  have hc (k : ℂ) : constantCoeff (algebraMap ℂ (Series ℂ) k) =
      algebraMap ℂ ℂ[X] k := by
    change constantCoeff (C (C k)) = C k
    simp
  have hx (A : Fin n → ℂ[X]) :
      constantCoeff ∘ (ξ ∘ A) = C ∘ (fun i => (A i).coeff 0) := by
    funext i
    simp only [Function.comp_apply, ξ, constantCoeff_apply, coe_mapRingHom, coeff_map]
  have hy (A : Fin n → ℂ[X]) : constantCoeff ∘ (η ∘ A) = A := by
    funext i; simp [η]
  change constantCoeff (pairAt M e s T) = _
  rw [pairAt_frame, map_expand _ hc, hx, hx, hy, hy]
  simp_rw [hu_zero, hv_zero, fun i => (hs i).2]
  exact color_sum T (uAt s ∘ collapse e) (z ∘ collapse e) _ _

end
end FQHEResearch.StaticD02
