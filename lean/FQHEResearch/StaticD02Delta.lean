import FQHEResearch.StaticD02Order

/-! A cleared homogeneous Vandermonde identity for polynomial spinors. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def pairs (n : ℕ) := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2)

def bracket {A : Type*} [CommRing A] (a b : Fin n → A) (e : Fin n × Fin n) :=
  a e.1 * b e.2 - a e.2 * b e.1

theorem delta_clear (a b : Fin (q+1) → ℂ) (ha : ∀ i, a i ≠ 0) :
    delta a b * (∏ e ∈ pairs (q+1), a e.1 * a e.2) =
      (∏ i, (a i) ^ q) * ∏ e ∈ pairs (q+1), bracket a b e := by
  let z := fun i => b i / a i
  have hd : delta a b = (∏ i, (a i) ^ q) * delta 1 z := by
    rw [delta, delta, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [mul_smul_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hh : a i ^ q = a i ^ (q - (π i).val) * a i ^ (π i).val := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (π i).isLt)]
    simp only [Pi.one_apply, one_pow, one_mul, z, div_pow]
    rw [hh, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (ha i))]
  unfold pairs
  rw [hd, mul_assoc, delta_one, chargedVandermonde, map_prod, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  simp only [chargedDifference, map_sub, MvPolynomial.eval_X, z, bracket]
  field_simp [ha]
  ring

open Polynomial

theorem delta_poly (a b : Fin (q+1) → ℂ[X]) (ha : ∀ i, a i ≠ 0) :
    delta a b * (∏ e ∈ pairs (q+1), a e.1 * a e.2) =
      (∏ i, (a i) ^ q) * ∏ e ∈ pairs (q+1), bracket a b e := by
  apply mul_left_cancel₀ (show ∏ i, a i ≠ 0 from Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  apply Polynomial.funext
  intro z
  change evalRingHom z _ = evalRingHom z _
  have hc (k : ℂ) : evalRingHom z (algebraMap ℂ ℂ[X] k) = algebraMap ℂ ℂ k := by simp
  simp only [map_mul, map_prod, map_delta _ hc, map_pow, bracket, map_sub]
  by_cases hz : ∀ i, evalRingHom z (a i) ≠ 0
  · exact congrArg ((∏ i, evalRingHom z (a i)) * ·)
      (delta_clear (evalRingHom z ∘ a) (evalRingHom z ∘ b) hz)
  · obtain ⟨i,hi⟩ := not_forall.mp hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (not_ne_iff.mp hi), zero_mul, zero_mul]

end
end FQHEResearch.StaticD02
