import FQHEResearch.StaticD02Kernel

/-! The determinant in the factorization is the full homogeneous pair product,
including at chart endpoints. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

theorem pair_powers {R : Type*} [CommMonoid R] (f : Fin (q+1) → R) :
    (∏ e ∈ pairs (q+1), f e.1 * f e.2) = ∏ i, f i ^ q := by
  rw [pairs, Finset.prod_mul_distrib, Finset.prod_filter, Finset.prod_filter,
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  have h (j : Fin (q+1)) :
      (if i < j then f i else 1) * (if j < i then f i else 1) =
      if j ≠ i then f i else 1 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h, h.ne', not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.mpr h.le]
  simp_rw [h]
  rw [← Finset.prod_filter, Finset.filter_ne', Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

open Polynomial

theorem delta_product (a b : Fin (q+1) → ℂ) :
    delta a b = ∏ e ∈ pairs (q+1), bracket a b e := by
  let A := fun i => X + C (a i)
  let B := fun i => C (b i)
  have ha (i : Fin (q+1)) : A i ≠ 0 := by
    intro he
    have h := congrArg (fun P : ℂ[X] => P.coeff 1) he
    simp [A] at h
  have h := delta_poly A B ha
  rw [pair_powers, mul_comm] at h
  have hh := mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero q (ha i)) h
  have hc (k : ℂ) : evalRingHom 0 (algebraMap ℂ ℂ[X] k) = algebraMap ℂ ℂ k := by simp
  have hz := congrArg (evalRingHom 0) hh
  rw [map_delta _ hc, map_prod] at hz
  simpa [bracket, A, B, Function.comp_def] using hz

theorem parent_product (p : ℕ) (T : Exterior m (q+1)) (s : Sample (q+1)) :
    wave _ _ (table _ _ _ (parent p m q T)) s =
      (∏ e ∈ pairs (q+1), (u e.1 s * v e.2 s - u e.2 s * v e.1 s))^p *
        wave _ _ T.val s := by
  rw [parent_wave, ContinuousMap.mul_apply, ContinuousMap.pow_apply]
  have hc (k : ℂ) : (ContinuousMap.evalAlgHom ℂ ℂ s).toRingHom (algebraMap ℂ (SphereField (q+1)) k) =
      algebraMap ℂ ℂ k := rfl
  rw [show delta u v s = delta (fun i => u i s) (fun i => v i s) from
    map_delta ((ContinuousMap.evalAlgHom ℂ ℂ s).toRingHom) hc u v, delta_product]
  rfl

end
end FQHEResearch.StaticD02
