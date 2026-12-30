import FQHEResearch.StaticD02Entry

/-! Pair-series constant term in the holomorphic relative variable. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def basisAt (e : Pair n) (s : Sample n) (M : ℕ) (i : Fin n) (k : Fin 2) :=
  if k = 0 then au e s M i else av e s M i

def form (E : Fin 2 → Fin 2 → ℂ) (a b : Fin 2 → ℂ[X]) : ℂ[X] :=
  ∑ i, ∑ j, C (E i j) * (a i * b j)

theorem form_eq (T : Table n m) (e : Pair n) (z y : Fin n → ℂ)
    (a b : Fin 2 → ℂ[X]) :
    form (entry T e z y) a b =
      ∑ β, C (slice T e z y β) * (a (β e.val.1) * b (β e.val.2)) := by
  simp only [form, entry, map_sum, Finset.sum_mul]
  simp_rw [show ∀ i : Fin 2, (∑ j : Fin 2, ∑ β : Color n,
      C (if β e.val.1 = i ∧ β e.val.2 = j then slice T e z y β else 0) * (a i * b j)) =
      ∑ β : Color n, ∑ j : Fin 2,
      C (if β e.val.1 = i ∧ β e.val.2 = j then slice T e z y β else 0) * (a i * b j)
      from fun i => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  simp [apply_ite C, ite_mul, ite_and]

def prefactor (m : ℕ) (e : Pair n) (s : Sample n) :=
  (∏ i, uAt s (collapse e i) ^ (m+1)) * ∏ i ∈ spectators e, star (uAt s i)

theorem prefactor_ne (m : ℕ) (e : Pair n) {s : Sample n} {z : Fin n → ℂ} (hs : Chart s z) :
    prefactor m e s ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hs (collapse e i)).1)
    (Finset.prod_ne_zero_iff.mpr fun i _ => star_ne_zero.mpr (hs i).1)

theorem spectator_eval (e : Pair n) (M : ℕ) {s : Sample n} {z : Fin n → ℂ}
    (hs : Chart s z) (β : Color n) :
    (∏ i ∈ spectators e, chooseColor (au e s M) (av e s M) β i) =
      C (∏ i ∈ spectators e, star (uAt s i)) *
      C (∏ i ∈ spectators e, weight (star (z i)) (β i)) := by
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨h₁,h₂⟩ := spectator_ne hi
  simp only [chooseColor, au, av, frame, if_neg h₁, if_neg h₂, weight]
  split_ifs <;> simp [(hs i).2, mul_comm]

theorem pair_form (T : Table n m) (e : Pair n) (M : ℕ)
    {s : Sample n} {z : Fin n → ℂ} (hs : Chart s z) :
    (pairAt M e s T).coeff 0 =
      C (prefactor m e s) * form (entry T e z (fun i => star (z i)))
        (basisAt e s M e.val.1) (basisAt e s M e.val.2) := by
  rw [pair_constant T e M hs, form_eq, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [prod_pair (chooseColor _ _ β) e, spectator_eval e M hs]
  simp only [slice, prefactor, map_mul, chooseColor, basisAt]
  ring

end
end FQHEResearch.StaticD02
